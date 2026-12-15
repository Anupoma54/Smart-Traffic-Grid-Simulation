#ifdef _WIN32
#define NOMINMAX
#include <windows.h>
#endif
#include <GL/glut.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <ctype.h>
#include <time.h>
#include <vector>
using namespace std;

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif


static const double WORLD_W = 1200, WORLD_H = 800;
static const double CXs[2] = {400, 800};
static const double CYs[2] = {250, 550};
static const double LW = 12;
static const double ROADH = 24;
static const double JB = 26;
static const double STOPD = 44;

static const double GREEN_FIXED = 8.0;
static const double YELLOW_T = 1.6, ALLRED_T = 0.8;
static const double MIN_GREEN = 4.0, MAX_GREEN = 16.0;
static const int LOW_MAX = 2;
static const int MOD_MAX = 6;

static const double ACC = 70, DEC = 150, BSAFE = 100;
static const double SIM_STEP = 0.04;

static const int    DX[4] = {1, 0, -1, 0};
static const int    DY[4] = {0, 1, 0, -1};
static const double DIRANG[4] = {0, 90, 180, 270};

enum { T_CAR = 0, T_BIKE, T_RICKSHAW, T_BUS, T_TRUCK, T_AMB };


struct Rng {
    unsigned s;
    void seed(unsigned x) { s = x ? x : 1; }
    unsigned next() { s ^= s << 13; s ^= s >> 17; s ^= s << 5; return s; }
    double uni() { return (next() & 0xFFFFFF) / 16777216.0; }
    int range(int n) { return (int)(uni() * n) % n; }
};


struct Car {
    double x, y, ang, tang, v, len, wid, vmax;
    int dir, line, nextJ, type, ridx;
    vector<int> route;
    float r, g, b;
    double wait, age, stuck;
    bool amb, tracked, braking;
};
struct Ped   { int cw; int state; double prog; int sign; double off; double wait; int shade; };
struct Sig   { int phase; int state; double t; };
struct Entry { int d, line, j; };
struct Stats { double totalWait; int passed; double runTime; double nextSample; };
struct Drop  { float x, y, l; };
struct RouteRes { bool ok; vector<int> moves; double cost; };


static vector<Car> cars;
static vector<Ped> peds;
static Sig   sig[4];
static Entry entries[8];
static int   exitJ[8], exitD[8];
static Stats stats[2];
static vector<float> graphData[2];
static Drop  drops[260];

static int  mode = 1;
static bool paused = false, night = false, rain = false, soundOn = true, smartRoute = true;
static int  density = 3, speedMul = 1;
static bool rush[8] = {false, false, false, false, false, false, false, false};
static int  pedsCrossed = 0;

static int    waitCnt[4][4];
static double appr[4][4];
static int    ambNeed[4];

static Rng rng, spawnRng;
static double animClock = 0, sirenT = 0;
static int winW = 1050, winH = 700, lastT = 0;
static int viewX = 0, viewY = 0, viewW = 1050, viewH = 700;
static char statusMsg[120] = "";
static double msgTimer = 0;


static int routeStart = -1, routeEnd = -1;
static RouteRes routeFast, routeShort;
static double trackedTime = -1, trackedEst = 0;


static int    cmpState = 0;
static double cmpT = 0;
static const double CMP_DUR = 150.0;
static double cmpRes[2][2];
static bool   cmpDone = false;


#ifdef _WIN32
static DWORD WINAPI beepThread(LPVOID p) {
    int* a = (int*)p;
    Beep(a[0], a[1]);
    delete[] a;
    return 0;
}
static void playBeep(int f, int d) {
    if (!soundOn) return;
    int* a = new int[2]; a[0] = f; a[1] = d;
    HANDLE h = CreateThread(NULL, 0, beepThread, a, 0, NULL);
    if (h) CloseHandle(h); else delete[] a;
}
#else
static void playBeep(int, int) {}
#endif

static void setMsg(const char* m) {
    strncpy(statusMsg, m, 119); statusMsg[119] = 0; msgTimer = 5.0;
}


static double laneCoord(int d, int line) {
    switch (d) {
        case 0: return CYs[line] + LW;
        case 1: return CXs[line] - LW;
        case 2: return CYs[line] - LW;
        default: return CXs[line] + LW;
    }
}
static int nbr(int j, int d) {
    int r = j / 2, c = j % 2;
    if (d == 0) return c == 1 ? -1 : j + 1;
    if (d == 1) return r == 1 ? -1 : j + 2;
    if (d == 2) return c == 0 ? -1 : j - 1;
    return r == 0 ? -1 : j - 2;
}
static void entryPos(int e, double& px, double& py) {
    int d = entries[e].d; double lc = laneCoord(d, entries[e].line);
    if (d == 0) { px = -20;  py = lc; }
    else if (d == 2) { px = 1220; py = lc; }
    else if (d == 1) { px = lc; py = -20; }
    else { px = lc; py = 820; }
}
static void exitPos(int k, double& px, double& py) {
    int j = exitJ[k], d = exitD[k], r = j / 2, c = j % 2;
    if (d == 0) { px = 1200; py = laneCoord(0, r); }
    else if (d == 2) { px = 0; py = laneCoord(2, r); }
    else if (d == 1) { px = laneCoord(1, c); py = 800; }
    else { px = laneCoord(3, c); py = 0; }
}
static const char* entryName(int e) {
    static const char* n[8] = {"West-low", "West-up", "East-low", "East-up",
                               "South-left", "South-right", "North-left", "North-right"};
    return n[e];
}
static const char* exitName(int k) {
    int j = exitJ[k], d = exitD[k], r = j / 2, c = j % 2;
    if (d == 0) return r == 0 ? "East-low" : "East-up";
    if (d == 2) return r == 0 ? "West-low" : "West-up";
    if (d == 1) return c == 0 ? "North-left" : "North-right";
    return c == 0 ? "South-left" : "South-right";
}


static double distToStop(const Car& c) {
    int j = c.nextJ, r = j / 2, col = j % 2;
    switch (c.dir) {
        case 0: return (CXs[col] - STOPD) - (c.x + c.len / 2);
        case 1: return (CYs[r] - STOPD) - (c.y + c.len / 2);
        case 2: return (c.x - c.len / 2) - (CXs[col] + STOPD);
        default: return (c.y - c.len / 2) - (CYs[r] + STOPD);
    }
}

static int lightState(int j, int d) {
    const Sig& s = sig[j];
    if ((d & 1) != s.phase) return 2;
    if (s.state == 0) return 0;
    if (s.state == 1) return 1;
    return 2;
}
static int lvl(int q) { return q <= LOW_MAX ? 0 : (q <= MOD_MAX ? 1 : 2); }
static const char* LVLN[3] = {"CLEAR", "MODERATE", "JAMMED"};


static void pedPos(const Ped& p, double& x, double& y) {
    int j = p.cw / 4, a = p.cw % 4, r = j / 2, c = j % 2;
    double cx = CXs[c] + DX[a] * 34.0 + DX[a] * p.off;
    double cy = CYs[r] + DY[a] * 34.0 + DY[a] * p.off;
    double nx = -DY[a], ny = DX[a];
    double q = p.sign > 0 ? p.prog : 1.0 - p.prog;
    double lat = -30 + 60 * q;
    x = cx + nx * lat; y = cy + ny * lat;
}


static RouteRes planRoute(int e, int xj, int xd, bool aware) {
    RouteRes res; res.ok = false; res.cost = 1e9;
    const double INF = 1e9;
    double dist[16], exitCost[16];
    int prev[16], exitPrev[16]; bool done[16];
    for (int i = 0; i < 16; i++) { dist[i] = INF; exitCost[i] = INF; prev[i] = -1; exitPrev[i] = -1; done[i] = false; }
    int s0 = entries[e].j * 4 + entries[e].d;
    dist[s0] = 4.0 + (aware ? 1.8 * waitCnt[entries[e].j][entries[e].d] : 0);
    for (int it = 0; it < 16; it++) {
        int s = -1; double best = INF;
        for (int i = 0; i < 16; i++) if (!done[i] && dist[i] < best) { best = dist[i]; s = i; }
        if (s < 0) break;
        done[s] = true;
        int j = s / 4, d = s % 4;
        for (int nd = 0; nd < 4; nd++) {
            if (nd == (d + 2) % 4) continue;
            double cross = 2.5 + (nd == d ? 0.0 : 1.0);
            int n = nbr(j, nd);
            if (n >= 0) {
                double seg = (nd & 1) ? 6.0 : 8.0;
                double nc = dist[s] + cross + seg + (aware ? 1.8 * waitCnt[n][nd] : 0);
                int st = n * 4 + nd;
                if (nc < dist[st]) { dist[st] = nc; prev[st] = s; }
            } else {
                double nc = dist[s] + cross + 4.0;
                int idx = j * 4 + nd;
                if (nc < exitCost[idx]) { exitCost[idx] = nc; exitPrev[idx] = s; }
            }
        }
    }
    int idx = xj * 4 + xd;
    if (exitCost[idx] >= INF) return res;
    vector<int> mv;
    mv.push_back(xd);
    int cur = exitPrev[idx];
    int guard = 0;
    while (cur != s0 && cur >= 0 && guard++ < 20) { mv.push_back(cur % 4); cur = prev[cur]; }
    for (int i = (int)mv.size() - 1; i >= 0; i--) res.moves.push_back(mv[i]);
    res.ok = true; res.cost = exitCost[idx];
    return res;
}

static bool randomRoute(int e, double u, vector<int>& moves) {
    int base = (int)(u * 8) % 8;
    for (int k = 0; k < 8; k++) {
        int x = (base + k) % 8;
        RouteRes r = planRoute(e, exitJ[x], exitD[x], smartRoute);
        if (r.ok && r.moves.size() <= 3) { moves = r.moves; return true; }
    }
    return false;
}

static void routePoints(int e, const vector<int>& moves, vector<double>& px, vector<double>& py) {
    double x, y; entryPos(e, x, y); px.push_back(x); py.push_back(y);
    int j = entries[e].j, d = entries[e].d;
    double tx = x, ty = y;
    for (size_t k = 0; k < moves.size(); k++) {
        int nd = moves[k], r = j / 2, c = j % 2;
        if ((d & 1) == 0) { ty = laneCoord(d, r); tx = ((nd & 1) == 0) ? CXs[c] : laneCoord(nd, c); }
        else              { tx = laneCoord(d, c); ty = ((nd & 1) == 1) ? CYs[r] : laneCoord(nd, r); }
        px.push_back(tx); py.push_back(ty);
        d = nd; j = nbr(j, nd);
        if (j < 0) break;
    }
    if (d == 0) { px.push_back(1220); py.push_back(ty); }
    else if (d == 2) { px.push_back(-20); py.push_back(ty); }
    else if (d == 1) { px.push_back(tx); py.push_back(820); }
    else { px.push_back(tx); py.push_back(-20); }
}
static void junctionsOnRoute(int e, const vector<int>& moves, vector<int>& js) {
    int j = entries[e].j;
    for (size_t k = 0; k < moves.size() && j >= 0; k++) { js.push_back(j); j = nbr(j, moves[k]); }
}


static void initType(Car& c, int type, Rng& R) {
    c.type = type;
    static const float pal[8][3] = {{0.85f,0.15f,0.15f},{0.15f,0.35f,0.85f},{0.95f,0.8f,0.15f},{0.2f,0.65f,0.3f},
                                    {0.9f,0.5f,0.1f},{0.6f,0.6f,0.65f},{0.55f,0.2f,0.7f},{0.1f,0.1f,0.12f}};
    int pc = R.range(8);
    c.r = pal[pc][0]; c.g = pal[pc][1]; c.b = pal[pc][2];
    double j = R.uni();
    switch (type) {
        case T_BIKE:     c.len = 13; c.wid = 6;  c.vmax = 70 + j * 12; break;
        case T_RICKSHAW: c.len = 19; c.wid = 10; c.vmax = 40 + j * 8;  c.r = 0.1f; c.g = 0.6f; c.b = 0.25f; break;
        case T_BUS:      c.len = 46; c.wid = 15; c.vmax = 46 + j * 8;  break;
        case T_TRUCK:    c.len = 40; c.wid = 14; c.vmax = 48 + j * 8;  break;
        case T_AMB:      c.len = 26; c.wid = 13; c.vmax = 100;         c.r = 1; c.g = 1; c.b = 1; break;
        default:         c.len = 24; c.wid = 12; c.vmax = 58 + j * 14; break;
    }
}
static bool spawnCar(int e, int type, const vector<int>& moves, bool tracked, Rng& R) {
    double px, py; entryPos(e, px, py);
    int d = entries[e].d;
    for (size_t k = 0; k < cars.size(); k++) {
        const Car& o = cars[k];
        if (o.dir != d) continue;
        double lat = (d & 1) ? fabs(o.x - px) : fabs(o.y - py);
        double ax  = (d & 1) ? fabs(o.y - py) : fabs(o.x - px);
        if (lat < 6 && ax < 60) return false;
    }
    Car c;
    c.x = px; c.y = py; c.dir = d; c.line = entries[e].line; c.nextJ = entries[e].j;
    c.ang = c.tang = DIRANG[d]; c.ridx = 0; c.route = moves;
    c.wait = 0; c.age = 0; c.stuck = 0; c.braking = false;
    c.amb = (type == T_AMB); c.tracked = tracked;
    initType(c, type, R);
    c.v = c.vmax * 0.6;
    if (tracked) { c.r = 1; c.g = 0.1f; c.b = 0.9f; }
    cars.push_back(c);
    return true;
}


static bool exitBlocked(size_t self) {
    const Car& c = cars[self];
    int j = c.nextJ, r = j / 2, col = j % 2;
    int nd = (c.ridx < (int)c.route.size()) ? c.route[c.ridx] : c.dir;
    int line = (nd & 1) ? col : r;
    double L = laneCoord(nd, line);
    double ctr = (nd & 1) ? CYs[r] : CXs[col];
    double sgn = (nd == 0 || nd == 1) ? 1 : -1;
    double need = c.len + 12;
    for (size_t k = 0; k < cars.size(); k++) {
        if (k == self) continue;
        const Car& o = cars[k];
        if (o.dir != nd) continue;
        double lat = (nd & 1) ? o.x : o.y;
        if (fabs(lat - L) > 5) continue;
        double ax = (nd & 1) ? o.y : o.x;
        double rel = (ax - ctr) * sgn;
        if (rel > -JB && rel < JB + need && o.v < 6) return true;
    }
    return false;
}


static void resetStats() {
    for (int m = 0; m < 2; m++) { stats[m].totalWait = 0; stats[m].passed = 0; stats[m].runTime = 0; stats[m].nextSample = 5; graphData[m].clear(); }
    pedsCrossed = 0; cmpDone = false;
}
static void resetWorld(unsigned seed) {
    cars.clear();
    peds.clear();
    for (int j = 0; j < 4; j++) {
        sig[j].phase = ((j / 2) + (j % 2)) % 2;
        sig[j].state = 0;
        sig[j].t = 0;
        ambNeed[j] = -1;
    }
    rng.seed(seed * 2654435761u + 7);
    spawnRng.seed(seed);
    trackedTime = -1;
    trackedEst = 0;
    sirenT = 0;
}
static void computeQueues() {
    memset(waitCnt, 0, sizeof(waitCnt));
    for (int j = 0; j < 4; j++) for (int d = 0; d < 4; d++) appr[j][d] = 0;
    for (size_t i = 0; i < cars.size(); i++) {
        const Car& c = cars[i];
        if (c.nextJ < 0) continue;
        double dist = distToStop(c);
        if (dist > -6 && dist < 230) {
            if (c.v < 7) waitCnt[c.nextJ][c.dir]++;
            else if (dist < 140) appr[c.nextJ][c.dir] += 1.0;
        }
    }
}
static double pressure(int j, int p) {
    return waitCnt[j][p] + waitCnt[j][p + 2] + 0.3 * (appr[j][p] + appr[j][p + 2]);
}
static void updateSignals(double dt) {
    for (int j = 0; j < 4; j++) {
        Sig& s = sig[j];
        s.t += dt;
        if (s.state == 0) {
            bool sw = false;
            if (ambNeed[j] >= 0) {
                if (ambNeed[j] == s.phase) sw = false;
                else if (s.t > 1.5) sw = true;
            } else if (mode == 0) {
                if (s.t >= GREEN_FIXED) sw = true;
            } else {
                double qc = pressure(j, s.phase), qo = pressure(j, 1 - s.phase);
                if (s.t >= MIN_GREEN && ((qo > qc + 1.0) || (qc < 0.5 && qo > 0.5))) sw = true;
                if (s.t >= MAX_GREEN && qo > 0.5) sw = true;
            }
            if (sw) { s.state = 1; s.t = 0; }
        } else if (s.state == 1) {
            if (s.t >= YELLOW_T) { s.state = 2; s.t = 0; }
        } else {
            if (s.t >= ALLRED_T) { s.phase = 1 - s.phase; s.state = 0; s.t = 0; }
        }
    }
}
static void updatePeds(double dt) {

    int waitingAt[16]; memset(waitingAt, 0, sizeof(waitingAt));
    for (size_t i = 0; i < peds.size(); i++) if (peds[i].state == 0) waitingAt[peds[i].cw]++;
    if (peds.size() < 36) {
        for (int cw = 0; cw < 16; cw++) {
            if (waitingAt[cw] >= 3) continue;
            if (rng.uni() < 0.010 * density * dt * 4) {
                Ped p; p.cw = cw; p.state = 0; p.prog = 0; p.sign = (rng.uni() < 0.5) ? 1 : -1;
                p.off = (rng.uni() - 0.5) * 8; p.wait = 0; p.shade = rng.range(4);
                peds.push_back(p);
            }
        }
    }
    for (size_t i = 0; i < peds.size(); i++) {
        Ped& p = peds[i];
        int j = p.cw / 4, a = p.cw % 4, r = j / 2, c = j % 2;
        if (p.state == 0) {
            p.wait += dt;
            const Sig& s = sig[j];
            bool ok = (s.phase != (a & 1)) && s.state == 0 && s.t > 1.0;
            if (ok) {
                double cxw = CXs[c] + DX[a] * 34.0, cyw = CYs[r] + DY[a] * 34.0;
                for (size_t k = 0; k < cars.size(); k++) {
                    const Car& o = cars[k];
                    double al = fabs((o.x - cxw) * DX[a] + (o.y - cyw) * DY[a]);
                    double la = fabs((o.x - cxw) * (-DY[a]) + (o.y - cyw) * DX[a]);
                    if (al < o.len / 2 + 6 && la < 30) { ok = false; break; }
                }
            }
            if (ok) p.state = 1;
        } else {
            p.prog += dt * 18.0 / 60.0;
        }
    }
    vector<Ped> keep;
    for (size_t i = 0; i < peds.size(); i++) {
        if (peds[i].state == 1 && peds[i].prog >= 1.0) pedsCrossed++;
        else keep.push_back(peds[i]);
    }
    peds = keep;
}
static void spawnTraffic(double dt) {
    for (int e = 0; e < 8; e++) {
        double rate = 0.04 * density * (rush[e] ? 3.0 : 1.0);

        double roll = spawnRng.uni(), tr = spawnRng.uni(), du = spawnRng.uni();
        if (roll >= rate * dt) continue;
        int type = tr < 0.45 ? T_CAR : tr < 0.63 ? T_BIKE : tr < 0.81 ? T_RICKSHAW : tr < 0.91 ? T_BUS : T_TRUCK;
        vector<int> mv;
        if (!randomRoute(e, du, mv)) continue;
        spawnCar(e, type, mv, false, spawnRng);
    }
}
static void updateCars(double dt) {
    double pox[64], poy[64]; int np = 0;
    for (size_t i = 0; i < peds.size() && np < 64; i++)
        if (peds[i].state == 1) { pedPos(peds[i], pox[np], poy[np]); np++; }

    for (size_t i = 0; i < cars.size(); i++) {
        Car& c = cars[i];
        double vmax = c.vmax * (rain ? 0.78 : 1.0);
        double minGap = rain ? 9 : 6;
        double freeD = 1e9;

        for (size_t k = 0; k < cars.size(); k++) {
            if (k == i) continue;
            const Car& o = cars[k];
            if (o.dir != c.dir) continue;
            double lat, ahead;
            if (c.dir & 1) { lat = fabs(o.x - c.x); ahead = (o.y - c.y) * DY[c.dir]; }
            else           { lat = fabs(o.y - c.y); ahead = (o.x - c.x) * DX[c.dir]; }
            if (lat < 5 && ahead > 0) {
                double g = ahead - (c.len + o.len) / 2 - minGap;
                if (g < freeD) freeD = g;
            }
        }

        for (int k = 0; k < np; k++) {
            double lat, ahead;
            if (c.dir & 1) { lat = fabs(poy[k] * 0 + pox[k] - c.x); ahead = (poy[k] - c.y) * DY[c.dir]; }
            else           { lat = fabs(poy[k] - c.y); ahead = (pox[k] - c.x) * DX[c.dir]; }
            if (lat < 11 && ahead > 0) {
                double g = ahead - c.len / 2 - 10;
                if (g < freeD) freeD = g;
            }
        }

        if (c.nextJ >= 0) {
            double dist = distToStop(c);
            bool stopLine = false;
            if (dist > -2) {
                int ls = lightState(c.nextJ, c.dir);
                if (ls == 2) stopLine = true;
                else if (ls == 1) { double bd = c.v * c.v / (2 * DEC) + 3; if (dist > bd) stopLine = true; }
                else if (!c.amb && c.stuck < 15 && dist < 10 && exitBlocked(i)) stopLine = true;
            }
            if (stopLine) { double f = dist - 1.0; if (f < freeD) freeD = f; }
        }

        double vdes = vmax;
        if (freeD <= 0) vdes = 0;
        else { double vs = sqrt(2 * BSAFE * freeD); if (vs < vdes) vdes = vs; }
        double pv = c.v;
        if (c.v < vdes) { c.v += ACC * dt; if (c.v > vdes) c.v = vdes; }
        else            { c.v -= DEC * dt; if (c.v < vdes) c.v = vdes; }
        double adv = c.v * dt;
        if (freeD < 1e8) { double m = freeD > 0 ? freeD : 0; if (adv > m) { adv = m; c.v = adv / dt; } }
        c.braking = (c.v < pv - 0.05) || c.v < 1.0;
        c.x += DX[c.dir] * adv; c.y += DY[c.dir] * adv;
        c.age += dt;
        if (c.v < 3.0) c.wait += dt;
        if (c.v < 0.5) c.stuck += dt; else c.stuck = 0;


        if (c.nextJ >= 0) {
            int j = c.nextJ, r = j / 2, col = j % 2;
            int nd = (c.ridx < (int)c.route.size()) ? c.route[c.ridx] : c.dir;
            if (nd == c.dir) {
                bool passed;
                switch (c.dir) {
                    case 0: passed = c.x >= CXs[col]; break;
                    case 1: passed = c.y >= CYs[r]; break;
                    case 2: passed = c.x <= CXs[col]; break;
                    default: passed = c.y <= CYs[r];
                }
                if (passed) { c.ridx++; c.nextJ = nbr(j, c.dir); }
            } else {
                bool reached;
                if (nd & 1) { double tc = laneCoord(nd, col); reached = (c.dir == 0) ? c.x >= tc : c.x <= tc; if (reached) c.x = tc; }
                else        { double tc = laneCoord(nd, r);   reached = (c.dir == 1) ? c.y >= tc : c.y <= tc; if (reached) c.y = tc; }
                if (reached) { c.dir = nd; c.line = (nd & 1) ? col : r; c.ridx++; c.nextJ = nbr(j, nd); }
            }
        }
        c.tang = DIRANG[c.dir];
        double da = c.tang - c.ang;
        while (da > 180) da -= 360;
        while (da < -180) da += 360;
        double step = 260 * dt;
        if (da > step) da = step; if (da < -step) da = -step;
        c.ang += da;
    }

    vector<Car> keep;
    for (size_t i = 0; i < cars.size(); i++) {
        const Car& c = cars[i];
        if (c.nextJ < 0 && (c.x < -60 || c.x > 1260 || c.y < -60 || c.y > 860)) {
            stats[mode].passed++; stats[mode].totalWait += c.wait;
            if (c.tracked) trackedTime = c.age;
        } else keep.push_back(c);
    }
    cars = keep;
}

static void saveResults() {
    FILE* f = fopen("results.txt", "w");
    if (!f) { setMsg("Could not write results.txt"); return; }
    fprintf(f, "Smart Traffic Grid Simulation - results\n");
    fprintf(f, "Density %d/5, rain %s, smart routing %s\n", density, rain ? "on" : "off", smartRoute ? "on" : "off");
    const char* nm[2] = {"FIXED", "ADAPTIVE"};
    for (int m = 0; m < 2; m++) {
        double avg = stats[m].passed ? stats[m].totalWait / stats[m].passed : 0;
        fprintf(f, "%-9s cars passed: %d  avg wait: %.2f s  run time: %.0f s\n", nm[m], stats[m].passed, avg, stats[m].runTime);
    }
    if (cmpRes[0][1] > 0 && cmpRes[1][1] > 0) {
        double imp = cmpRes[0][0] > 0 ? (cmpRes[0][0] - cmpRes[1][0]) / cmpRes[0][0] * 100 : 0;
        fprintf(f, "\nAuto-compare (%.0f s each, same traffic seed):\n", CMP_DUR);
        fprintf(f, "  Fixed    : %.0f cars, avg wait %.2f s\n", cmpRes[0][1], cmpRes[0][0]);
        fprintf(f, "  Adaptive : %.0f cars, avg wait %.2f s\n", cmpRes[1][1], cmpRes[1][0]);
        fprintf(f, "  Adaptive is %.1f %% %s\n", fabs(imp), imp >= 0 ? "better" : "worse");
    }
    fprintf(f, "\nPedestrians crossed: %d\n", pedsCrossed);
    fclose(f);
    setMsg("Saved results.txt");
}
static void startCompare() {
    cmpState = 1; cmpT = 0; cmpDone = false;
    resetStats(); resetWorld(20260101); mode = 0;
    cmpRes[0][0] = cmpRes[0][1] = cmpRes[1][0] = cmpRes[1][1] = 0;
    setMsg("Auto-compare started: fixed then adaptive");
}

static void simStep(double dt) {
    computeQueues();
    for (int j = 0; j < 4; j++) ambNeed[j] = -1;
    for (size_t i = 0; i < cars.size(); i++) {
        const Car& c = cars[i];
        if (c.amb && c.nextJ >= 0 && distToStop(c) < 300) ambNeed[c.nextJ] = c.dir & 1;
    }
    updateSignals(dt);
    updatePeds(dt);
    spawnTraffic(dt);
    updateCars(dt);
    stats[mode].runTime += dt;
    while (stats[mode].runTime >= stats[mode].nextSample) {
        float avg = stats[mode].passed ? (float)(stats[mode].totalWait / stats[mode].passed) : 0;
        graphData[mode].push_back(avg);
        if (graphData[mode].size() > 400) graphData[mode].erase(graphData[mode].begin());
        stats[mode].nextSample += 5;
    }
    if (cmpState) {
        cmpT += dt;
        if (cmpT >= CMP_DUR) {
            cmpRes[mode][0] = stats[mode].passed ? stats[mode].totalWait / stats[mode].passed : 0;
            cmpRes[mode][1] = stats[mode].passed;
            if (cmpState == 1) { cmpState = 2; cmpT = 0; resetWorld(20260101); mode = 1; }
            else { cmpState = 0; cmpDone = true; saveResults(); setMsg("Auto-compare finished (saved to results.txt)"); }
        }
    }
}

static void updateRoutePlan() {
    if (routeStart >= 0 && routeEnd >= 0) {
        routeFast  = planRoute(routeStart, exitJ[routeEnd], exitD[routeEnd], true);
        routeShort = planRoute(routeStart, exitJ[routeEnd], exitD[routeEnd], false);
    }
}

static void update(double dt) {
    if (dt <= 0.0) return;
    animClock += dt;
    if (msgTimer > 0) msgTimer -= dt;

    if (rain) for (int i = 0; i < 260; i++) {
        drops[i].y -= 520 * (float)dt; drops[i].x -= 70 * (float)dt;
        if (drops[i].y < 0 || drops[i].x < 0) { drops[i].y = 800 + rand() % 40; drops[i].x = (float)(rand() % 1300); }
    }
    static double planT = 0;
    planT += dt;
    if (planT > 0.3) { planT = 0; updateRoutePlan(); }

    if (cmpState) {
        for (int k = 0; k < 12; k++) { if (!cmpState) break; simStep(SIM_STEP); }

        return;
    }
    if (paused) return;
    double sim = dt * speedMul;
    int n = (int)ceil(sim / SIM_STEP);
    if (n < 1) n = 1;
    for (int k = 0; k < n; k++) simStep(sim / n);

    bool anyAmb = false;
    for (size_t i = 0; i < cars.size(); i++) if (cars[i].amb) anyAmb = true;
    if (anyAmb) {
        sirenT += dt;
        if (sirenT > 0.5) { sirenT = 0; static int tg = 0; tg ^= 1; playBeep(tg ? 900 : 650, 250); }
    }
}


static void rect(double x0, double y0, double x1, double y1) {
    glBegin(GL_QUADS);
    glVertex2d(x0, y0); glVertex2d(x1, y0); glVertex2d(x1, y1); glVertex2d(x0, y1);
    glEnd();
}
static void circle(double x, double y, double r) {
    glBegin(GL_TRIANGLE_FAN);
    glVertex2d(x, y);
    for (int i = 0; i <= 14; i++) { double a = i * 2 * M_PI / 14; glVertex2d(x + cos(a) * r, y + sin(a) * r); }
    glEnd();
}

static void fq(double ox, double oy, int d, double f0, double f1, double l0, double l1) {
    double fx = DX[d], fy = DY[d], lx = -fy, ly = fx;
    glBegin(GL_QUADS);
    glVertex2d(ox + fx * f0 + lx * l0, oy + fy * f0 + ly * l0);
    glVertex2d(ox + fx * f1 + lx * l0, oy + fy * f1 + ly * l0);
    glVertex2d(ox + fx * f1 + lx * l1, oy + fy * f1 + ly * l1);
    glVertex2d(ox + fx * f0 + lx * l1, oy + fy * f0 + ly * l1);
    glEnd();
}
static void txt(double x, double y, void* font, const char* s) {
    glRasterPos2d(x, y);
    for (; *s; ++s) glutBitmapCharacter(font, *s);
}
static void hl(double x, double& y, float r, float g, float b, const char* f, ...) {
    char buf[200]; va_list ap; va_start(ap, f); vsnprintf(buf, 200, f, ap); va_end(ap);
    glColor3f(r, g, b); txt(x, y, GLUT_BITMAP_HELVETICA_12, buf); y -= 15;
}
static void lvlColor(int l, float a) {
    if (l == 0) glColor4f(0.15f, 0.85f, 0.25f, a);
    else if (l == 1) glColor4f(0.98f, 0.82f, 0.1f, a);
    else glColor4f(0.95f, 0.18f, 0.12f, a);
}
static void panel(double x0, double y0, double x1, double y1, const char* title) {
    glColor4f(0.04f, 0.06f, 0.10f, 0.84f); rect(x0, y0, x1, y1);
    glColor4f(0.5f, 0.7f, 1.0f, 0.8f); glLineWidth(1.5f);
    glBegin(GL_LINE_LOOP); glVertex2d(x0, y0); glVertex2d(x1, y0); glVertex2d(x1, y1); glVertex2d(x0, y1); glEnd();
    glColor3f(1.0f, 0.85f, 0.2f); txt(x0 + 10, y1 - 20, GLUT_BITMAP_HELVETICA_18, title);
}


static void drawRoads() {
    float k = night ? 0.45f : 1.0f;
    glColor3f(0.16f * k, 0.32f * k, 0.16f * k); rect(0, 0, WORLD_W, WORLD_H);
    glColor3f(0.23f * k, 0.23f * k, 0.25f * k);
    for (int r = 0; r < 2; r++) rect(0, CYs[r] - ROADH, WORLD_W, CYs[r] + ROADH);
    for (int c = 0; c < 2; c++) rect(CXs[c] - ROADH, 0, CXs[c] + ROADH, WORLD_H);
    glColor3f(0.27f * k, 0.27f * k, 0.29f * k);
    for (int r = 0; r < 2; r++) for (int c = 0; c < 2; c++) rect(CXs[c] - JB, CYs[r] - JB, CXs[c] + JB, CYs[r] + JB);

    glColor3f(0.95f * k, 0.85f * k, 0.2f * k);
    for (int r = 0; r < 2; r++)
        for (double x = 0; x < WORLD_W; x += 26) {
            bool isNear = false;
for (int c = 0; c < 2; c++)
    if (fabs(x + 7 - CXs[c]) < JB + 8)
        isNear = true;

if (!isNear)
    rect(x, CYs[r] - 0.8, x + 14, CYs[r] + 0.8);
        }
    for (int c = 0; c < 2; c++)
        for (double y = 0; y < WORLD_H; y += 26) {
            bool isNear = false;
for (int r = 0; r < 2; r++)
    if (fabs(y + 7 - CYs[r]) < JB + 8)
        isNear = true;
        }
    glColor3f(0.85f * k, 0.85f * k, 0.85f * k);
    for (int r = 0; r < 2; r++) {
        for (int s = 0; s < 2; s++) {
            double yy = CYs[r] + (s ? ROADH : -ROADH);
            rect(0, yy - 0.8, CXs[0] - JB, yy + 0.8);
            rect(CXs[0] + JB, yy - 0.8, CXs[1] - JB, yy + 0.8);
            rect(CXs[1] + JB, yy - 0.8, WORLD_W, yy + 0.8);
        }
    }
    for (int c = 0; c < 2; c++) {
        for (int s = 0; s < 2; s++) {
            double xx = CXs[c] + (s ? ROADH : -ROADH);
            rect(xx - 0.8, 0, xx + 0.8, CYs[0] - JB);
            rect(xx - 0.8, CYs[0] + JB, xx + 0.8, CYs[1] - JB);
            rect(xx - 0.8, CYs[1] + JB, xx + 0.8, WORLD_H);
        }
    }

    for (int j = 0; j < 4; j++) {
        double cx = CXs[j % 2], cy = CYs[j / 2];
        glColor3f(0.92f * k, 0.92f * k, 0.92f * k);
        for (int a = 0; a < 4; a++)
            for (int i = 0; i < 6; i++) { double l0 = -22 + i * 8; fq(cx, cy, a, 28, 40, l0, l0 + 4); }
        for (int d = 0; d < 4; d++) fq(cx, cy, d, -STOPD - 2.5, -STOPD, 0, 24);
    }
}
static void drawCongestion() {
    for (int j = 0; j < 4; j++) {
        double cx = CXs[j % 2], cy = CYs[j / 2];
        for (int d = 0; d < 4; d++) {
            int q = waitCnt[j][d];
            lvlColor(lvl(q), 0.38f);
            fq(cx, cy, d, -STOPD - 150, -STOPD - 4, 1, 23);
            if (q > 0) {
                char b[8]; sprintf(b, "%d", q);
                double fx = DX[d], fy = DY[d], lx = -fy, ly = fx;
                glColor3f(1, 1, 1);
                txt(cx + fx * (-STOPD - 16) + lx * 10, cy + fy * (-STOPD - 16) + ly * 10, GLUT_BITMAP_HELVETICA_12, b);
            }
        }
    }
}
static void drawSignals() {
    for (int j = 0; j < 4; j++) {
        double cx = CXs[j % 2], cy = CYs[j / 2];
        for (int d = 0; d < 4; d++) {
            double fx = DX[d], fy = DY[d], lx = -fy, ly = fx;
            double px = cx + fx * (-(STOPD + 6)) + lx * 31, py = cy + fy * (-(STOPD + 6)) + ly * 31;
            glColor3f(0.05f, 0.05f, 0.05f); fq(px, py, d, -15, 15, -5.5, 5.5);
            int ls = lightState(j, d);
            double fo[3] = {-8, 0, 8};
            for (int i = 0; i < 3; i++) {
                bool on = (i == 0 && ls == 2) || (i == 1 && ls == 1) || (i == 2 && ls == 0);
                if (i == 0) glColor3f(on ? 1.0f : 0.25f, on ? 0.1f : 0.05f, 0.05f);
                else if (i == 1) glColor3f(on ? 1.0f : 0.25f, on ? 0.85f : 0.2f, 0.05f);
                else glColor3f(0.05f, on ? 0.95f : 0.22f, on ? 0.25f : 0.05f);
                circle(px + fx * fo[i], py + fy * fo[i], 3.2);
            }
        }
    }
}
static void drawCar(const Car& c) {
    glPushMatrix();
    glTranslated(c.x, c.y, 0); glRotated(c.ang, 0, 0, 1);
    double L = c.len / 2, W = c.wid / 2;
    if (night) {
        glBegin(GL_TRIANGLES);
        glColor4f(1.0f, 0.95f, 0.6f, 0.45f); glVertex2d(L, 0);
        glColor4f(1.0f, 0.95f, 0.6f, 0.0f);  glVertex2d(L + 55, -W * 3.2); glVertex2d(L + 55, W * 3.2);
        glEnd();
    }
    switch (c.type) {
        case T_BIKE:
            glColor3f(0.12f, 0.12f, 0.14f); rect(-L, -W * 0.35, L, W * 0.35);
            glColor3f(0.2f, 0.2f, 0.2f); rect(L * 0.45, -W * 1.2, L * 0.65, W * 1.2);
            glColor3f(c.r, c.g, c.b); circle(-L * 0.1, 0, W * 0.95);
            break;
        case T_RICKSHAW:
            glColor3f(c.r, c.g, c.b); rect(-L, -W, L, W);
            glColor3f(0.05f, 0.05f, 0.05f); rect(-L * 0.85, -W * 0.85, L * 0.25, W * 0.85);
            glColor3f(0.7f, 0.85f, 1.0f); rect(L * 0.3, -W * 0.6, L * 0.6, W * 0.6);
            break;
        case T_BUS:
            glColor3f(c.r, c.g, c.b); rect(-L, -W, L, W);
            glColor3f(0.75f, 0.88f, 1.0f); rect(-L * 0.9, -W * 0.7, L * 0.75, W * 0.7);
            glColor3f(c.r * 0.7f, c.g * 0.7f, c.b * 0.7f);
            for (int i = 0; i < 5; i++) { double x = -L * 0.9 + i * (L * 1.65 / 5); rect(x, -W * 0.72, x + 1.2, W * 0.72); }
            glColor3f(0.2f, 0.25f, 0.35f); rect(L * 0.78, -W * 0.75, L * 0.96, W * 0.75);
            break;
        case T_TRUCK:
            glColor3f(0.78f, 0.78f, 0.8f); rect(-L, -W, L * 0.2, W);
            glColor3f(0.5f, 0.5f, 0.52f); rect(-L, -W, -L + 1.5, W);
            glColor3f(c.r, c.g, c.b); rect(L * 0.28, -W * 0.95, L, W * 0.95);
            glColor3f(0.2f, 0.25f, 0.35f); rect(L * 0.75, -W * 0.7, L * 0.95, W * 0.7);
            break;
        case T_AMB: {
            glColor3f(1, 1, 1); rect(-L, -W, L, W);
            glColor3f(0.9f, 0.1f, 0.1f); rect(-L * 0.35, -W * 0.18, L * 0.1, W * 0.18); rect(-L * 0.12, -W * 0.5, L * 0.0, W * 0.5);
            glColor3f(0.2f, 0.25f, 0.35f); rect(L * 0.6, -W * 0.7, L * 0.9, W * 0.7);
            bool fl = ((int)(animClock * 6)) & 1;
            if (fl) glColor3f(1, 0.1f, 0.1f); else glColor3f(0.1f, 0.3f, 1);
            rect(L * 0.3, -W * 0.8, L * 0.5, W * 0.8);
            break; }
        default:
            glColor3f(c.r, c.g, c.b); rect(-L, -W, L, W);
            glColor3f(c.r * 0.75f, c.g * 0.75f, c.b * 0.75f); rect(-L * 0.45, -W * 0.75, L * 0.3, W * 0.75);
            glColor3f(0.2f, 0.25f, 0.35f); rect(L * 0.35, -W * 0.7, L * 0.6, W * 0.7);
    }
    if (c.type != T_BIKE) {
        glColor3f(1.0f, 0.95f, 0.6f); rect(L - 1.6, -W * 0.9, L, -W * 0.45); rect(L - 1.6, W * 0.45, L, W * 0.9);
        if (c.braking) glColor3f(1.0f, 0.1f, 0.1f); else glColor3f(0.45f, 0.05f, 0.05f);
        rect(-L, -W * 0.9, -L + 1.6, -W * 0.45); rect(-L, W * 0.45, -L + 1.6, W * 0.9);
    } else if (c.braking) { glColor3f(1, 0.1f, 0.1f); rect(-L, -1, -L + 1.5, 1); }
    if (c.tracked) { glColor4f(1, 0.2f, 0.9f, 0.9f); glLineWidth(2); glBegin(GL_LINE_LOOP); glVertex2d(-L - 3, -W - 3); glVertex2d(L + 3, -W - 3); glVertex2d(L + 3, W + 3); glVertex2d(-L - 3, W + 3); glEnd(); }
    glPopMatrix();
}
static void drawPeds() {
    static const float cols[4][3] = {{0.95f,0.4f,0.3f},{0.3f,0.7f,0.95f},{0.95f,0.85f,0.3f},{0.8f,0.4f,0.9f}};
    for (size_t i = 0; i < peds.size(); i++) {
        double x, y; pedPos(peds[i], x, y);
        const float* c = cols[peds[i].shade];
        glColor3f(c[0], c[1], c[2]); circle(x, y, 3.6);
        glColor3f(0.95f, 0.8f, 0.65f); circle(x, y, 1.9);
    }
}
static void drawRain() {
    if (!rain) return;
    glColor4f(0.1f, 0.12f, 0.25f, 0.18f); rect(0, 0, WORLD_W, WORLD_H);
    glColor4f(0.75f, 0.85f, 1.0f, 0.55f); glLineWidth(1.0f);
    glBegin(GL_LINES);
    for (int i = 0; i < 260; i++) { glVertex2f(drops[i].x, drops[i].y); glVertex2f(drops[i].x - 3, drops[i].y - 11); }
    glEnd();
}
static void drawRouteOverlay() {

    if (routeStart < 0 || routeEnd < 0) {
        glPointSize(1);
        for (int k = 0; k < 8; k++) {
            double x, y;
            if (routeStart < 0) { entryPos(k, x, y); glColor4f(0.3f, 0.6f, 1.0f, 0.9f); }
            else { exitPos(k, x, y); glColor4f(1.0f, 0.6f, 0.2f, 0.9f); }
            if (x < 12) x = 12; if (x > 1188) x = 1188; if (y < 12) y = 12; if (y > 788) y = 788;
            circle(x, y, 6);
        }
    }
    if (routeStart >= 0) {
        double x, y; entryPos(routeStart, x, y);
        if (x < 14) x = 14; if (x > 1186) x = 1186; if (y < 14) y = 14; if (y > 786) y = 786;
        glColor3f(0.1f, 0.9f, 0.3f); circle(x, y, 9); glColor3f(0, 0, 0); txt(x - 3, y - 4, GLUT_BITMAP_HELVETICA_12, "S");
    }
    if (routeEnd >= 0) {
        double x, y; exitPos(routeEnd, x, y);
        if (x < 14) x = 14; if (x > 1186) x = 1186; if (y < 14) y = 14; if (y > 786) y = 786;
        glColor3f(0.95f, 0.2f, 0.2f); circle(x, y, 9); glColor3f(1, 1, 1); txt(x - 4, y - 4, GLUT_BITMAP_HELVETICA_12, "D");
    }
    if (routeStart >= 0 && routeEnd >= 0) {
        if (routeShort.ok && routeFast.ok && routeShort.moves != routeFast.moves) {
            vector<double> sx, sy; routePoints(routeStart, routeShort.moves, sx, sy);
            glColor4f(1.0f, 0.55f, 0.1f, 0.85f); glLineWidth(3);
            glEnable(GL_LINE_STIPPLE); glLineStipple(2, 0x00FF);
            glBegin(GL_LINE_STRIP); for (size_t i = 0; i < sx.size(); i++) glVertex2d(sx[i], sy[i]); glEnd();
            glDisable(GL_LINE_STIPPLE);
        }
        if (routeFast.ok) {
            vector<double> fx, fy; routePoints(routeStart, routeFast.moves, fx, fy);
            glColor4f(0.1f, 1.0f, 1.0f, 0.9f); glLineWidth(5);
            glBegin(GL_LINE_STRIP); for (size_t i = 0; i < fx.size(); i++) glVertex2d(fx[i], fy[i]); glEnd();
        }
    }
}


static void drawGraph(double x0, double y0, double x1, double y1) {
    double gx0 = x0 + 36, gx1 = x1 - 14, gy0 = y0 + 22, gy1 = y1 - 38;
    glColor4f(0.08f, 0.10f, 0.16f, 0.95f); rect(gx0, gy0, gx1, gy1);
    double ymax = 10; size_t maxN = 12;
    for (int m = 0; m < 2; m++) {
        for (size_t i = 0; i < graphData[m].size(); i++) if (graphData[m][i] > ymax) ymax = graphData[m][i];
        if (graphData[m].size() > maxN) maxN = graphData[m].size();
    }
    ymax *= 1.1;
    for (int k = 0; k <= 4; k++) {
        double y = gy0 + (gy1 - gy0) * k / 4.0;
        glColor4f(0.4f, 0.45f, 0.55f, 0.6f); glLineWidth(1);
        glBegin(GL_LINES); glVertex2d(gx0, y); glVertex2d(gx1, y); glEnd();
        char b[16]; sprintf(b, "%d", (int)(ymax * k / 4.0 + 0.5));
        glColor3f(0.8f, 0.85f, 0.9f); txt(x0 + 8, y - 4, GLUT_BITMAP_HELVETICA_10, b);
    }
    for (int m = 0; m < 2; m++) {
        if (graphData[m].size() < 2) continue;
        if (m == 0) glColor3f(1.0f, 0.6f, 0.15f); else glColor3f(0.2f, 0.9f, 1.0f);
        glLineWidth(2.2f);
        glBegin(GL_LINE_STRIP);
        for (size_t i = 0; i < graphData[m].size(); i++)
            glVertex2d(gx0 + (gx1 - gx0) * i / (double)(maxN - 1), gy0 + (gy1 - gy0) * graphData[m][i] / ymax);
        glEnd();
    }
    glColor3f(0.7f, 0.75f, 0.85f); txt(gx0, y0 + 7, GLUT_BITMAP_HELVETICA_10, "time (1 point = 5 s of that mode)   y: avg wait (s)");
    glColor3f(1.0f, 0.6f, 0.15f); txt(x1 - 150, y1 - 18, GLUT_BITMAP_HELVETICA_12, "Fixed");
    glColor3f(0.2f, 0.9f, 1.0f);  txt(x1 - 95,  y1 - 18, GLUT_BITMAP_HELVETICA_12, "Adaptive");
}
static void drawHUD() {

    {
        double x0 = 8, y0 = 585, x1 = 372, y1 = 792; panel(x0, y0, x1, y1, "STATUS");
        double y = y1 - 42; double x = x0 + 10;
        if (mode == 0) hl(x, y, 1, 0.7f, 0.3f, "Mode: FIXED TIMER (%.0f s per phase)", GREEN_FIXED);
        else           hl(x, y, 0.3f, 1, 0.9f, "Mode: ADAPTIVE (longest queue first)");
        hl(x, y, 0.9f, 0.9f, 0.9f, "Speed x%d  Density %d/5  Night %s  Rain %s", speedMul, density, night ? "ON" : "OFF", rain ? "ON" : "OFF");
        hl(x, y, 0.9f, 0.9f, 0.9f, "Routing: %s", smartRoute ? "congestion-aware" : "shortest distance");
        int na = 0; for (size_t i = 0; i < cars.size(); i++) if (cars[i].amb) na++;
        hl(x, y, 0.9f, 0.9f, 0.9f, "Vehicles: %d   Ambulances: %d   Peds: %d", (int)cars.size(), na, (int)peds.size());
        bool anyRush = false; for (int e = 0; e < 8; e++) if (rush[e]) anyRush = true;
        hl(x, y, anyRush ? 1.0f : 0.7f, anyRush ? 0.5f : 0.7f, anyRush ? 0.4f : 0.7f, "Uneven rush traffic: %s   Sound: %s", anyRush ? "ON" : "OFF", soundOn ? "ON" : "OFF");
        static const char* jn[4] = {"J1 (SW)", "J2 (SE)", "J3 (NW)", "J4 (NE)"};
        for (int j = 0; j < 4; j++) {
            const char* ax = sig[j].phase == 0 ? "East-West" : "North-South";
            const char* st = sig[j].state == 0 ? "GREEN" : (sig[j].state == 1 ? "YELLOW" : "ALL-RED");
            if (sig[j].state == 0) hl(x, y, 0.4f, 1, 0.4f, "%s: %s %s %.1fs", jn[j], ax, st, sig[j].t);
            else hl(x, y, 1, 0.85f, 0.3f, "%s: %s %s", jn[j], ax, st);
        }
        if (paused) hl(x, y, 1, 0.3f, 0.3f, "*** PAUSED ***");
        else if (msgTimer > 0) hl(x, y, 1, 1, 0.4f, "%s", statusMsg);
    }

    {
        double x0 = 828, y0 = 585, x1 = 1192, y1 = 792; panel(x0, y0, x1, y1, "STATISTICS");
        double y = y1 - 42, x = x0 + 10;
        double af = stats[0].passed ? stats[0].totalWait / stats[0].passed : 0;
        double aa = stats[1].passed ? stats[1].totalWait / stats[1].passed : 0;
        hl(x, y, 1, 0.7f, 0.3f, "FIXED   : %d cars | avg wait %.1f s", stats[0].passed, af);
        hl(x, y, 0.8f, 0.55f, 0.3f, "          run time %.0f s", stats[0].runTime);
        hl(x, y, 0.3f, 1, 0.9f, "ADAPTIVE: %d cars | avg wait %.1f s", stats[1].passed, aa);
        hl(x, y, 0.3f, 0.7f, 0.7f, "          run time %.0f s", stats[1].runTime);
        y -= 4;
        if (stats[0].passed > 5 && stats[1].passed > 5 && af > 0) {
            double imp = (af - aa) / af * 100;
            if (imp >= 0) hl(x, y, 0.4f, 1, 0.4f, "Adaptive waits %.0f%% LESS than fixed", imp);
            else hl(x, y, 1, 0.5f, 0.4f, "Adaptive waits %.0f%% MORE than fixed", -imp);
            double rt0 = stats[0].runTime, rt1 = stats[1].runTime;
            if (fabs(rt0 - rt1) > 0.2 * (rt0 > rt1 ? rt0 : rt1)) hl(x, y, 0.9f, 0.8f, 0.4f, "(run times differ - press C for a fair test)");
        } else hl(x, y, 0.75f, 0.75f, 0.75f, "Run both modes (M) or press C to compare");
        y -= 4;
        hl(x, y, 0.9f, 0.9f, 0.9f, "Pedestrians crossed: %d", pedsCrossed);
        hl(x, y, 0.9f, 0.9f, 0.9f, "Congestion limits: CLEAR 0-%d, MOD %d-%d, JAM %d+", LOW_MAX, LOW_MAX + 1, MOD_MAX, MOD_MAX + 1);
    }

    { double x0 = 8, y0 = 8, x1 = 372, y1 = 215; panel(x0, y0, x1, y1, "AVG WAIT GRAPH"); drawGraph(x0, y0, x1, y1); }

    {
        double x0 = 828, y0 = 8, x1 = 1192, y1 = 215; panel(x0, y0, x1, y1, "CONGESTION MONITOR");
        static const char* jn[4] = {"J1 SW", "J2 SE", "J3 NW", "J4 NE"};
        int tot[4], mxl[4];
        for (int j = 0; j < 4; j++) {
            tot[j] = 0; int mq = 0;
            for (int d = 0; d < 4; d++) { tot[j] += waitCnt[j][d]; if (waitCnt[j][d] > mq) mq = waitCnt[j][d]; }
            mxl[j] = lvl(mq);
        }
        int best = 0, worst = 0;
        for (int j = 1; j < 4; j++) { if (tot[j] < tot[best]) best = j; if (tot[j] > tot[worst]) worst = j; }
        for (int j = 0; j < 4; j++) {
            double ry = y1 - 52 - j * 30;
            glColor3f(0.9f, 0.9f, 0.9f); txt(x0 + 10, ry, GLUT_BITMAP_HELVETICA_12, jn[j]);
            glColor4f(0.15f, 0.17f, 0.22f, 1); rect(x0 + 62, ry - 3, x0 + 232, ry + 12);
            double w = 170.0 * (tot[j] > 20 ? 20 : tot[j]) / 20.0;
            lvlColor(mxl[j], 1); rect(x0 + 62, ry - 3, x0 + 62 + w, ry + 12);
            char b[40]; sprintf(b, "%d  %s", tot[j], LVLN[mxl[j]]);
            glColor3f(1, 1, 1); txt(x0 + 240, ry, GLUT_BITMAP_HELVETICA_12, b);
        }
        double y = y0 + 34, x = x0 + 10;
        hl(x, y, 0.4f, 1, 0.4f, "Clearest junction: %s", jn[best]);
        double yy = y0 + 49; (void)yy;
        glColor3f(1, 0.5f, 0.4f); txt(x, y0 + 19, GLUT_BITMAP_HELVETICA_12, "");
        char b2[64]; sprintf(b2, "Most jammed: %s (%d waiting)", jn[worst], tot[worst]);
        glColor3f(1, 0.5f, 0.4f); txt(x, y0 + 14, GLUT_BITMAP_HELVETICA_12, b2);
    }

    {
        double x0 = 428, y0 = 585, x1 = 772, y1 = 792; panel(x0, y0, x1, y1, "CONTROLS");
        double y = y1 - 40, x = x0 + 10;
        float a = 0.85f;
        hl(x, y, a, a, a, "M mode   P pause   +/- density   F speed");
        hl(x, y, a, a, a, "U uneven rush   N night   W rain   X sound");
        hl(x, y, a, a, a, "E ambulance   H horn   G smart routing");
        hl(x, y, a, a, a, "C auto-compare   S save results   R reset");
        hl(x, y, a, a, a, "L launch test vehicle   T clear route");
        hl(x, y, a, a, a, "Esc quit");
        y -= 6;
        hl(x, y, 1, 0.9f, 0.4f, "Mouse: left-click = set route START,");
        hl(x, y, 1, 0.9f, 0.4f, "then DESTINATION (3rd click restarts)");
        hl(x, y, 1, 0.9f, 0.4f, "Right-click = ambulance on nearest entry");
    }

    {
        double x0 = 428, y0 = 280, x1 = 772, y1 = 520; panel(x0, y0, x1, y1, "ROUTE PLANNER");
        double y = y1 - 40, x = x0 + 10;
        if (routeStart < 0) hl(x, y, 0.9f, 0.9f, 0.9f, "Click an entry (blue dot) as START.");
        else hl(x, y, 0.4f, 1, 0.5f, "Start: %s", entryName(routeStart));
        if (routeStart >= 0 && routeEnd < 0) hl(x, y, 0.9f, 0.9f, 0.9f, "Now click an exit (orange dot) as DEST.");
        if (routeEnd >= 0) hl(x, y, 1, 0.5f, 0.5f, "Destination: %s", exitName(routeEnd));
        if (routeStart >= 0 && routeEnd >= 0 && routeFast.ok) {
            vector<int> js; junctionsOnRoute(routeStart, routeFast.moves, js);
            char path[100] = ""; static const char* jn[4] = {"J1", "J2", "J3", "J4"};
            for (size_t i = 0; i < js.size(); i++) { strcat(path, jn[js[i]]); if (i + 1 < js.size()) strcat(path, " > "); }
            hl(x, y, 0.2f, 1, 1, "Best route (now): %.0f s", routeFast.cost);
            hl(x, y, 0.2f, 1, 1, "via %s", path);
            if (routeShort.ok) {

                double live = 0;
                {
                    int j = entries[routeStart].j, d = entries[routeStart].d;
                    live = 4.0 + 1.8 * waitCnt[j][d];
                    for (size_t k = 0; k < routeShort.moves.size(); k++) {
                        int nd = routeShort.moves[k];
                        live += 2.5 + (nd == d ? 0.0 : 1.0);
                        int n = nbr(j, nd);
                        if (n >= 0) live += ((nd & 1) ? 6.0 : 8.0) + 1.8 * waitCnt[n][nd]; else live += 4.0;
                        d = nd; j = n; if (j < 0) break;
                    }
                }
                bool same = routeShort.moves == routeFast.moves;
                if (same) hl(x, y, 0.8f, 0.9f, 0.8f, "Same as the shortest-distance route.");
                else {
                    hl(x, y, 1, 0.65f, 0.2f, "Shortest-distance route now: %.0f s", live);
                    hl(x, y, 0.4f, 1, 0.4f, "Time saved by congestion-aware: %.0f s", live - routeFast.cost);
                }
            }
            y -= 4;
            hl(x, y, 1, 0.5f, 1, "Test vehicle (L): magenta outline");
            if (trackedTime >= 0) hl(x, y, 1, 0.7f, 1, "Last trip %.0f s (estimated %.0f s)", trackedTime, trackedEst);
        } else if (routeStart >= 0 && routeEnd >= 0) hl(x, y, 1, 0.4f, 0.4f, "No route found.");
        y -= 4;
        hl(x, y, 0.7f, 0.7f, 0.7f, "Cyan line = best route. Dashed orange =");
        hl(x, y, 0.7f, 0.7f, 0.7f, "shortest distance route (if different).");
    }

    {
        double x0 = 428, y0 = 8, x1 = 772, y1 = 215; panel(x0, y0, x1, y1, "AUTO-COMPARE");
        double y = y1 - 40, x = x0 + 10;
        if (cmpState) {
            hl(x, y, 1, 0.9f, 0.3f, "Running %s test...", cmpState == 1 ? "FIXED" : "ADAPTIVE");
            hl(x, y, 0.9f, 0.9f, 0.9f, "Progress: %.0f / %.0f s (simulated)", cmpT, CMP_DUR);
            glColor3f(0.2f, 0.2f, 0.25f); rect(x0 + 10, y - 6, x0 + 330, y + 4);
            glColor3f(0.3f, 0.9f, 0.4f); rect(x0 + 10, y - 6, x0 + 10 + 320 * (cmpT / CMP_DUR), y + 4);
            y -= 18;
            hl(x, y, 0.8f, 0.8f, 0.8f, "Same random traffic for both. C = cancel.");
        } else if (cmpDone) {
            double imp = cmpRes[0][0] > 0 ? (cmpRes[0][0] - cmpRes[1][0]) / cmpRes[0][0] * 100 : 0;
            hl(x, y, 1, 0.7f, 0.3f, "Fixed   : %.0f cars, avg wait %.1f s", cmpRes[0][1], cmpRes[0][0]);
            hl(x, y, 0.3f, 1, 0.9f, "Adaptive: %.0f cars, avg wait %.1f s", cmpRes[1][1], cmpRes[1][0]);
            if (imp >= 0) hl(x, y, 0.4f, 1, 0.4f, "Adaptive is %.1f%% better", imp);
            else hl(x, y, 1, 0.5f, 0.4f, "Adaptive is %.1f%% worse", -imp);
            hl(x, y, 0.8f, 0.8f, 0.8f, "Saved in results.txt  (C = run again)");
        } else {
            hl(x, y, 0.85f, 0.85f, 0.85f, "Press C: runs %.0f s of FIXED, then", CMP_DUR);
            hl(x, y, 0.85f, 0.85f, 0.85f, "%.0f s of ADAPTIVE with identical traffic", CMP_DUR);
            hl(x, y, 0.85f, 0.85f, 0.85f, "and shows a fair comparison.");
            hl(x, y, 0.7f, 0.7f, 0.7f, "Tip: press U first for uneven traffic.");
        }
    }

    {
        double x0 = 8, y0 = 280, x1 = 372, y1 = 520; panel(x0, y0, x1, y1, "LEGEND");
        double y = y1 - 42, x = x0 + 10;
        for (int l = 0; l < 3; l++) {
            lvlColor(l, 1); rect(x, y - 3, x + 18, y + 9);
            char b[64];
            if (l == 0) sprintf(b, "CLEAR: 0-%d cars waiting", LOW_MAX);
            else if (l == 1) sprintf(b, "MODERATE: %d-%d cars waiting", LOW_MAX + 1, MOD_MAX);
            else sprintf(b, "JAMMED: %d+ cars waiting", MOD_MAX + 1);
            glColor3f(1, 1, 1); txt(x + 26, y, GLUT_BITMAP_HELVETICA_12, b); y -= 18;
        }
        y -= 6;
        hl(x, y, 0.85f, 0.85f, 0.85f, "The tinted lane + number in front of each");
        hl(x, y, 0.85f, 0.85f, 0.85f, "stop line = cars waiting on that approach.");
        y -= 6;
        hl(x, y, 0.85f, 0.85f, 0.85f, "Signals are per junction (2 phases):");
        hl(x, y, 0.85f, 0.85f, 0.85f, "East-West  or  North-South gets green.");
        hl(x, y, 0.85f, 0.85f, 0.85f, "Pedestrians cross only on their red.");
        hl(x, y, 0.85f, 0.85f, 0.85f, "Vehicles keep to the LEFT side.");
    }

    {
        double x0 = 828, y0 = 280, x1 = 1192, y1 = 520; panel(x0, y0, x1, y1, "VEHICLES ON MAP");
        int cnt[6] = {0, 0, 0, 0, 0, 0};
        for (size_t i = 0; i < cars.size(); i++) cnt[cars[i].type]++;
        double y = y1 - 42, x = x0 + 10;
        hl(x, y, 0.9f, 0.9f, 0.9f, "Cars       : %d", cnt[T_CAR]);
        hl(x, y, 0.9f, 0.9f, 0.9f, "Motorbikes : %d", cnt[T_BIKE]);
        hl(x, y, 0.9f, 0.9f, 0.9f, "CNG/Rickshaw: %d", cnt[T_RICKSHAW]);
        hl(x, y, 0.9f, 0.9f, 0.9f, "Buses      : %d", cnt[T_BUS]);
        hl(x, y, 0.9f, 0.9f, 0.9f, "Trucks     : %d", cnt[T_TRUCK]);
        hl(x, y, 1.0f, 0.5f, 0.5f, "Ambulances : %d", cnt[T_AMB]);
        y -= 6;
        hl(x, y, 0.8f, 0.8f, 0.8f, "Slower types (rickshaw, bus) create");
        hl(x, y, 0.8f, 0.8f, 0.8f, "queues; bikes are fastest.");
        hl(x, y, 0.8f, 0.8f, 0.8f, "Rain: -22%% speed, bigger gaps.");
    }
}


static void display() {
    glClearColor(0, 0, 0, 1); glClear(GL_COLOR_BUFFER_BIT);
    glMatrixMode(GL_PROJECTION); glLoadIdentity(); glOrtho(0, WORLD_W, 0, WORLD_H, -1, 1);
    glMatrixMode(GL_MODELVIEW); glLoadIdentity();
    drawRoads();
    drawCongestion();
    if (night) { glColor4f(0.0f, 0.0f, 0.10f, 0.5f); rect(0, 0, WORLD_W, WORLD_H); }
    drawSignals();
    drawRouteOverlay();
    for (size_t i = 0; i < cars.size(); i++) drawCar(cars[i]);
    drawPeds();
    drawRain();
    drawHUD();
    glutSwapBuffers();
}
static void timerCB(int) {
    int now = glutGet(GLUT_ELAPSED_TIME);
    double dt = (now - lastT) / 1000.0; lastT = now;
    if (dt > 0.05) dt = 0.05;
    if (dt < 0) dt = 0;
    update(dt);
    glutPostRedisplay();
    glutTimerFunc(16, timerCB, 0);
}
static void reshape(int w, int h) {
    winW = w > 1 ? w : 1;
    winH = h > 1 ? h : 1;


    const double worldAspect = WORLD_W / WORLD_H;
    double windowAspect = (double)winW / (double)winH;

    if (windowAspect > worldAspect) {
        viewH = winH;
        viewW = (int)(viewH * worldAspect);
        viewX = (winW - viewW) / 2;
        viewY = 0;
    } else {
        viewW = winW;
        viewH = (int)(viewW / worldAspect);
        viewX = 0;
        viewY = (winH - viewH) / 2;
    }
    if (viewW < 1) viewW = 1;
    if (viewH < 1) viewH = 1;
    glViewport(viewX, viewY, viewW, viewH);
}
static void spawnAmbulance(int e) {
    vector<int> mv;
    if (!randomRoute(e, rng.uni(), mv)) return;
    if (spawnCar(e, T_AMB, mv, false, rng)) setMsg("Ambulance dispatched - signals will give it green");
    else setMsg("Entry is busy, try again");
}
static void keyboard(unsigned char k, int, int) {
    k = (unsigned char)tolower(k);
    switch (k) {
        case 27: exit(0);
        case 'm': if (!cmpState) { mode = 1 - mode; setMsg(mode ? "Adaptive signals" : "Fixed-timer signals"); } break;
        case 'p': case ' ': paused = !paused; break;
        case '+': case '=': if (density < 5) density++; break;
        case '-': case '_': if (density > 1) density--; break;
        case 'f': speedMul = (speedMul == 1) ? 2 : (speedMul == 2 ? 4 : 1); break;
        case 'u': { bool on = !(rush[0] || rush[1] || rush[4]); rush[0] = rush[1] = rush[4] = on; setMsg(on ? "Uneven traffic: West and South-left rush" : "Uneven traffic off"); break; }
        case 'n': night = !night; break;
        case 'w': rain = !rain; if (rain) for (int i = 0; i < 260; i++) { drops[i].x = (float)(rand() % 1300); drops[i].y = (float)(rand() % 800); drops[i].l = 10; } break;
        case 'x': soundOn = !soundOn; break;
        case 'h': playBeep(430, 180); break;
        case 'g': smartRoute = !smartRoute; setMsg(smartRoute ? "Vehicles avoid congested roads" : "Vehicles take shortest roads"); break;
        case 'e': if (!cmpState) spawnAmbulance(rng.range(8)); break;
        case 'c': if (cmpState) { cmpState = 0; setMsg("Auto-compare cancelled"); } else startCompare(); break;
        case 's': saveResults(); break;
        case 'r': if (!cmpState) { resetStats(); resetWorld((unsigned)time(NULL)); setMsg("Reset"); } break;
        case 't': routeStart = routeEnd = -1; break;
        case 'l':
            if (routeStart >= 0 && routeEnd >= 0 && routeFast.ok) {
                if (spawnCar(routeStart, T_CAR, routeFast.moves, true, rng)) { trackedEst = routeFast.cost; trackedTime = -1; setMsg("Test vehicle launched (magenta)"); }
                else setMsg("Entry busy, try again");
            } else setMsg("Set a route first (click start, then destination)");
            break;
    }
}
static void mouse(int btn, int state, int x, int y) {
    if (state != GLUT_DOWN) return;

    double px = (double)x;
    double py = (double)(winH - y);
    if (px < viewX || px >= viewX + viewW || py < viewY || py >= viewY + viewH)
        return;
    double wx = (px - viewX) * WORLD_W / viewW;
    double wy = (py - viewY) * WORLD_H / viewH;
    if (btn == GLUT_LEFT_BUTTON) {
        if (routeStart >= 0 && routeEnd >= 0) { routeStart = routeEnd = -1; }
        if (routeStart < 0) {
            int bk = 0; double bd = 1e18;
            for (int e = 0; e < 8; e++) { double px, py; entryPos(e, px, py); double d = (px - wx) * (px - wx) + (py - wy) * (py - wy); if (d < bd) { bd = d; bk = e; } }
            routeStart = bk;
        } else {
            int bk = 0; double bd = 1e18;
            for (int k = 0; k < 8; k++) { double px, py; exitPos(k, px, py); double d = (px - wx) * (px - wx) + (py - wy) * (py - wy); if (d < bd) { bd = d; bk = k; } }
            routeEnd = bk; updateRoutePlan();
            if (!routeFast.ok) setMsg("No route between these points");
        }
    } else if (btn == GLUT_RIGHT_BUTTON && !cmpState) {
        int bk = 0; double bd = 1e18;
        for (int e = 0; e < 8; e++) { double px, py; entryPos(e, px, py); double d = (px - wx) * (px - wx) + (py - wy) * (py - wy); if (d < bd) { bd = d; bk = e; } }
        spawnAmbulance(bk);
    }
}

#ifdef SIMTEST
static void simReport() {
    for (int m = 0; m < 2; m++)
        printf("mode %d: passed %d avgwait %.2f run %.0f\n", m, stats[m].passed, stats[m].passed ? stats[m].totalWait / stats[m].passed : 0, stats[m].runTime);
    printf("cars on map %d peds %d crossed %d cmpRes F(%.1f,%.0f) A(%.1f,%.0f)\n", (int)cars.size(), (int)peds.size(), pedsCrossed, cmpRes[0][0], cmpRes[0][1], cmpRes[1][0], cmpRes[1][1]);
    int stuck = 0; for (size_t i = 0; i < cars.size(); i++) if (cars[i].v < 0.5) stuck++;
    printf("stopped cars %d, tracked time %.1f est %.1f\n", stuck, trackedTime, trackedEst);
}
#endif

int main(int argc, char** argv) {
    glutInit(&argc, argv);
    glutInitDisplayMode(GLUT_DOUBLE | GLUT_RGB);
    glutInitWindowSize(winW, winH);
    glutInitWindowPosition(60, 30);
    glutCreateWindow("Smart Traffic Grid Simulation - OpenGL");
    glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glEnable(GL_LINE_SMOOTH);

    static const Entry E0[8] = {{0,0,0},{0,1,2},{2,0,1},{2,1,3},{1,0,0},{1,1,1},{3,0,2},{3,1,3}};
    for (int i = 0; i < 8; i++) entries[i] = E0[i];
    int k = 0;
    for (int j = 0; j < 4; j++) for (int d = 0; d < 4; d++) if (nbr(j, d) < 0) { exitJ[k] = j; exitD[k] = d; k++; }
    for (int i = 0; i < 260; i++) { drops[i].x = (float)(rand() % 1300); drops[i].y = (float)(rand() % 800); drops[i].l = 10; }
    routeFast.ok = routeShort.ok = false;
    cmpRes[0][0] = cmpRes[0][1] = cmpRes[1][0] = cmpRes[1][1] = 0;
    resetStats(); resetWorld((unsigned)time(NULL));
    memset(waitCnt, 0, sizeof(waitCnt)); memset(appr, 0, sizeof(appr));
    for (int j = 0; j < 4; j++) ambNeed[j] = -1;

    glutDisplayFunc(display);
    glutReshapeFunc(reshape);
    glutKeyboardFunc(keyboard);
    glutMouseFunc(mouse);
    lastT = glutGet(GLUT_ELAPSED_TIME);
    glutTimerFunc(16, timerCB, 0);
#ifdef SIMTEST
    atexit(simReport);
#endif
    glutMainLoop();
    return 0;
}

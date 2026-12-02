/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Checker
public import Li2Lean.P0.CA.Pinned.Root127CrossMultiplyRollout

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.Root127TermsEq

/- Source-derived proof decomposition; no certificate/data changes.
   Provenance: our final2502 term definitions plus generic List congruence. -/

theorem range_step {α : Type*} (f : ℕ → List α) (n : ℕ) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  rw [List.range_succ, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem range_add8 {α : Type*} (f : ℕ → List α) (n : ℕ) :
    (List.range (n + 8)).flatMap f = (List.range n).flatMap f ++ (f n ++ (f (n + 1) ++ (f (n + 2) ++ (f (n + 3) ++ (f (n + 4) ++ (f (n + 5) ++ (f (n + 6) ++ (f (n + 7) ++ [])))))))) := by
  rw [range_step f (n + 7), range_step f (n + 6), range_step f (n + 5), range_step f (n + 4), range_step f (n + 3), range_step f (n + 2), range_step f (n + 1), range_step f n]
  simp only [List.append_assoc, List.append_nil]

def literal_t390 : ℚ × ℚ := ((1 / 1 : ℚ), (-1 / 4 : ℚ))
def literal_t389 : ℚ × ℚ := ((-1 / 1 : ℚ), (-5 / 4 : ℚ))
def literal_t388 : ℚ × ℚ := ((1 / 1 : ℚ), (0 / 1 : ℚ))
def literal_t387 : ℚ × ℚ := ((-1 / 1 : ℚ), (-2 / 1 : ℚ))
def literal_t386 : ℚ × ℚ := ((-1 / 1 : ℚ), (1 / 2 : ℚ))
def literal_t385 : ℚ × ℚ := ((1 / 1 : ℚ), (0 / 1 : ℚ))
def literal_t384 : ℚ × ℚ := ((-1 / 15625000000 : ℚ), (-1 / 4 : ℚ))
def literal_t383 : ℚ × ℚ := ((1 / 15625000000 : ℚ), (-9 / 32 : ℚ))
def literal_t382 : ℚ × ℚ := ((0 / 1 : ℚ), (-9 / 32 : ℚ))
def literal_t381 : ℚ × ℚ := ((0 / 1 : ℚ), (-5 / 16 : ℚ))
def literal_t380 : ℚ × ℚ := ((0 / 1 : ℚ), (-5 / 16 : ℚ))
def literal_t379 : ℚ × ℚ := ((0 / 1 : ℚ), (-11 / 32 : ℚ))
def literal_t378 : ℚ × ℚ := ((-1652688729 / 7812500000 : ℚ), (-11 / 32 : ℚ))
def literal_t377 : ℚ × ℚ := ((1652688729 / 7812500000 : ℚ), (-3 / 8 : ℚ))
def literal_t376 : ℚ × ℚ := ((-55882459 / 78125000 : ℚ), (-3 / 8 : ℚ))
def literal_t375 : ℚ × ℚ := ((55882459 / 78125000 : ℚ), (-13 / 32 : ℚ))
def literal_t374 : ℚ × ℚ := ((-13871961963 / 15625000000 : ℚ), (-13 / 32 : ℚ))
def literal_t373 : ℚ × ℚ := ((13871961963 / 15625000000 : ℚ), (-7 / 16 : ℚ))
def literal_t372 : ℚ × ℚ := ((-8054071093 / 7812500000 : ℚ), (-7 / 16 : ℚ))
def literal_t371 : ℚ × ℚ := ((8054071093 / 7812500000 : ℚ), (-15 / 32 : ℚ))
def literal_t370 : ℚ × ℚ := ((-2224296333 / 1953125000 : ℚ), (-15 / 32 : ℚ))
def literal_t369 : ℚ × ℚ := ((2224296333 / 1953125000 : ℚ), (-1 / 2 : ℚ))
def literal_t368 : ℚ × ℚ := ((-19186950079 / 15625000000 : ℚ), (-1 / 2 : ℚ))
def literal_t367 : ℚ × ℚ := ((19186950079 / 15625000000 : ℚ), (-17 / 32 : ℚ))
def literal_t366 : ℚ × ℚ := ((-10186784499 / 7812500000 : ℚ), (-17 / 32 : ℚ))
def literal_t365 : ℚ × ℚ := ((10186784499 / 7812500000 : ℚ), (-9 / 16 : ℚ))
def literal_t364 : ℚ × ℚ := ((-10708305979 / 7812500000 : ℚ), (-9 / 16 : ℚ))
def literal_t363 : ℚ × ℚ := ((10708305979 / 7812500000 : ℚ), (-19 / 32 : ℚ))
def literal_t362 : ℚ × ℚ := ((-4471558009 / 3125000000 : ℚ), (-19 / 32 : ℚ))
def literal_t361 : ℚ × ℚ := ((4471558009 / 3125000000 : ℚ), (-5 / 8 : ℚ))
def literal_t360 : ℚ × ℚ := ((-2903469197 / 1953125000 : ℚ), (-5 / 8 : ℚ))
def literal_t359 : ℚ × ℚ := ((2903469197 / 1953125000 : ℚ), (-21 / 32 : ℚ))
def literal_t358 : ℚ × ℚ := ((-24052577563 / 15625000000 : ℚ), (-21 / 32 : ℚ))
def literal_t357 : ℚ × ℚ := ((24052577563 / 15625000000 : ℚ), (-11 / 16 : ℚ))
def literal_t356 : ℚ × ℚ := ((-4971208563 / 3125000000 : ℚ), (-11 / 16 : ℚ))
def literal_t355 : ℚ × ℚ := ((4971208563 / 3125000000 : ℚ), (-23 / 32 : ℚ))
def literal_t354 : ℚ × ℚ := ((-25664897069 / 15625000000 : ℚ), (-23 / 32 : ℚ))
def literal_t353 : ℚ × ℚ := ((25664897069 / 15625000000 : ℚ), (-3 / 4 : ℚ))
def literal_t352 : ℚ × ℚ := ((-26508790413 / 15625000000 : ℚ), (-3 / 4 : ℚ))
def literal_t351 : ℚ × ℚ := ((26508790413 / 15625000000 : ℚ), (-25 / 32 : ℚ))
def literal_t350 : ℚ × ℚ := ((-13735660673 / 7812500000 : ℚ), (-25 / 32 : ℚ))
def literal_t349 : ℚ × ℚ := ((13735660673 / 7812500000 : ℚ), (-13 / 16 : ℚ))
def literal_t348 : ℚ × ℚ := ((-14245700063 / 7812500000 : ℚ), (-13 / 16 : ℚ))
def literal_t347 : ℚ × ℚ := ((14245700063 / 7812500000 : ℚ), (-27 / 32 : ℚ))
def literal_t346 : ℚ × ℚ := ((-2 / 1 : ℚ), (-27 / 32 : ℚ))
def literal_t345 : ℚ × ℚ := ((2 / 1 : ℚ), (-7 / 8 : ℚ))
def literal_t344 : ℚ × ℚ := ((-2 / 1 : ℚ), (-7 / 8 : ℚ))
def literal_t343 : ℚ × ℚ := ((2 / 1 : ℚ), (-29 / 32 : ℚ))
def literal_t342 : ℚ × ℚ := ((-2 / 1 : ℚ), (-29 / 32 : ℚ))
def literal_t341 : ℚ × ℚ := ((2 / 1 : ℚ), (-15 / 16 : ℚ))
def literal_t340 : ℚ × ℚ := ((-2 / 1 : ℚ), (-15 / 16 : ℚ))
def literal_t339 : ℚ × ℚ := ((2 / 1 : ℚ), (-31 / 32 : ℚ))
def literal_t338 : ℚ × ℚ := ((-2 / 1 : ℚ), (-31 / 32 : ℚ))
def literal_t337 : ℚ × ℚ := ((2 / 1 : ℚ), (-1 / 1 : ℚ))
def literal_t336 : ℚ × ℚ := ((-2 / 1 : ℚ), (-1 / 1 : ℚ))
def literal_t335 : ℚ × ℚ := ((2 / 1 : ℚ), (-33 / 32 : ℚ))
def literal_t334 : ℚ × ℚ := ((-2 / 1 : ℚ), (-33 / 32 : ℚ))
def literal_t333 : ℚ × ℚ := ((2 / 1 : ℚ), (-17 / 16 : ℚ))
def literal_t332 : ℚ × ℚ := ((-2 / 1 : ℚ), (-17 / 16 : ℚ))
def literal_t331 : ℚ × ℚ := ((2 / 1 : ℚ), (-35 / 32 : ℚ))
def literal_t330 : ℚ × ℚ := ((-2 / 1 : ℚ), (-35 / 32 : ℚ))
def literal_t329 : ℚ × ℚ := ((2 / 1 : ℚ), (-9 / 8 : ℚ))
def literal_t328 : ℚ × ℚ := ((-2 / 1 : ℚ), (-9 / 8 : ℚ))
def literal_t327 : ℚ × ℚ := ((2 / 1 : ℚ), (-37 / 32 : ℚ))
def literal_t326 : ℚ × ℚ := ((-2 / 1 : ℚ), (-37 / 32 : ℚ))
def literal_t325 : ℚ × ℚ := ((2 / 1 : ℚ), (-19 / 16 : ℚ))
def literal_t324 : ℚ × ℚ := ((-2 / 1 : ℚ), (-19 / 16 : ℚ))
def literal_t323 : ℚ × ℚ := ((2 / 1 : ℚ), (-39 / 32 : ℚ))
def literal_t322 : ℚ × ℚ := ((-2 / 1 : ℚ), (-39 / 32 : ℚ))
def literal_t321 : ℚ × ℚ := ((2 / 1 : ℚ), (-5 / 4 : ℚ))
def literal_t320 : ℚ × ℚ := ((-7812499999 / 7812500000 : ℚ), (17 / 32 : ℚ))
def literal_t319 : ℚ × ℚ := ((7812499999 / 7812500000 : ℚ), (1 / 2 : ℚ))
def literal_t318 : ℚ × ℚ := ((-1 / 1 : ℚ), (9 / 16 : ℚ))
def literal_t317 : ℚ × ℚ := ((1 / 1 : ℚ), (17 / 32 : ℚ))
def literal_t316 : ℚ × ℚ := ((-1 / 1 : ℚ), (19 / 32 : ℚ))
def literal_t315 : ℚ × ℚ := ((1 / 1 : ℚ), (9 / 16 : ℚ))
def literal_t314 : ℚ × ℚ := ((-1 / 1 : ℚ), (5 / 8 : ℚ))
def literal_t313 : ℚ × ℚ := ((1 / 1 : ℚ), (19 / 32 : ℚ))
def literal_t312 : ℚ × ℚ := ((-1 / 1 : ℚ), (21 / 32 : ℚ))
def literal_t311 : ℚ × ℚ := ((1 / 1 : ℚ), (5 / 8 : ℚ))
def literal_t310 : ℚ × ℚ := ((-1 / 1 : ℚ), (11 / 16 : ℚ))
def literal_t309 : ℚ × ℚ := ((1 / 1 : ℚ), (21 / 32 : ℚ))
def literal_t308 : ℚ × ℚ := ((-1 / 1 : ℚ), (23 / 32 : ℚ))
def literal_t307 : ℚ × ℚ := ((1 / 1 : ℚ), (11 / 16 : ℚ))
def literal_t306 : ℚ × ℚ := ((-1 / 1 : ℚ), (3 / 4 : ℚ))
def literal_t305 : ℚ × ℚ := ((1 / 1 : ℚ), (23 / 32 : ℚ))
def literal_t304 : ℚ × ℚ := ((-1 / 1 : ℚ), (25 / 32 : ℚ))
def literal_t303 : ℚ × ℚ := ((1 / 1 : ℚ), (3 / 4 : ℚ))
def literal_t302 : ℚ × ℚ := ((-211639859 / 250000000 : ℚ), (13 / 16 : ℚ))
def literal_t301 : ℚ × ℚ := ((211639859 / 250000000 : ℚ), (25 / 32 : ℚ))
def literal_t300 : ℚ × ℚ := ((-5792069021 / 7812500000 : ℚ), (27 / 32 : ℚ))
def literal_t299 : ℚ × ℚ := ((5792069021 / 7812500000 : ℚ), (13 / 16 : ℚ))
def literal_t298 : ℚ × ℚ := ((-665222737 / 976562500 : ℚ), (7 / 8 : ℚ))
def literal_t297 : ℚ × ℚ := ((665222737 / 976562500 : ℚ), (27 / 32 : ℚ))
def literal_t296 : ℚ × ℚ := ((-9890761169 / 15625000000 : ℚ), (29 / 32 : ℚ))
def literal_t295 : ℚ × ℚ := ((9890761169 / 15625000000 : ℚ), (7 / 8 : ℚ))
def literal_t294 : ℚ × ℚ := ((-3711678093 / 6250000000 : ℚ), (15 / 16 : ℚ))
def literal_t293 : ℚ × ℚ := ((3711678093 / 6250000000 : ℚ), (29 / 32 : ℚ))
def literal_t292 : ℚ × ℚ := ((-2190069287 / 3906250000 : ℚ), (31 / 32 : ℚ))
def literal_t291 : ℚ × ℚ := ((2190069287 / 3906250000 : ℚ), (15 / 16 : ℚ))
def literal_t290 : ℚ × ℚ := ((-3324266461 / 6250000000 : ℚ), (1 / 1 : ℚ))
def literal_t289 : ℚ × ℚ := ((3324266461 / 6250000000 : ℚ), (31 / 32 : ℚ))
def literal_t288 : ℚ × ℚ := ((-7914623777 / 15625000000 : ℚ), (33 / 32 : ℚ))
def literal_t287 : ℚ × ℚ := ((7914623777 / 15625000000 : ℚ), (1 / 1 : ℚ))
def literal_t286 : ℚ × ℚ := ((-3024439621 / 6250000000 : ℚ), (17 / 16 : ℚ))
def literal_t285 : ℚ × ℚ := ((3024439621 / 6250000000 : ℚ), (33 / 32 : ℚ))
def literal_t284 : ℚ × ℚ := ((-14485194529 / 31250000000 : ℚ), (35 / 32 : ℚ))
def literal_t283 : ℚ × ℚ := ((14485194529 / 31250000000 : ℚ), (17 / 16 : ℚ))
def literal_t282 : ℚ × ℚ := ((-6953118713 / 15625000000 : ℚ), (9 / 8 : ℚ))
def literal_t281 : ℚ × ℚ := ((6953118713 / 15625000000 : ℚ), (35 / 32 : ℚ))
def literal_t280 : ℚ × ℚ := ((-13376883297 / 31250000000 : ℚ), (37 / 32 : ℚ))
def literal_t279 : ℚ × ℚ := ((13376883297 / 31250000000 : ℚ), (9 / 8 : ℚ))
def literal_t278 : ℚ × ℚ := ((-6444962947 / 15625000000 : ℚ), (19 / 16 : ℚ))
def literal_t277 : ℚ × ℚ := ((6444962947 / 15625000000 : ℚ), (37 / 32 : ℚ))
def literal_t276 : ℚ × ℚ := ((-12439646139 / 31250000000 : ℚ), (39 / 32 : ℚ))
def literal_t275 : ℚ × ℚ := ((12439646139 / 31250000000 : ℚ), (19 / 16 : ℚ))
def literal_t274 : ℚ × ℚ := ((-375672797 / 976562500 : ℚ), (5 / 4 : ℚ))
def literal_t273 : ℚ × ℚ := ((375672797 / 976562500 : ℚ), (39 / 32 : ℚ))
def literal_t272 : ℚ × ℚ := ((-290794937 / 781250000 : ℚ), (41 / 32 : ℚ))
def literal_t271 : ℚ × ℚ := ((290794937 / 781250000 : ℚ), (5 / 4 : ℚ))
def literal_t270 : ℚ × ℚ := ((-563367217 / 1562500000 : ℚ), (21 / 16 : ℚ))
def literal_t269 : ℚ × ℚ := ((563367217 / 1562500000 : ℚ), (41 / 32 : ℚ))
def literal_t268 : ℚ × ℚ := ((-10925183341 / 31250000000 : ℚ), (43 / 32 : ℚ))
def literal_t267 : ℚ × ℚ := ((10925183341 / 31250000000 : ℚ), (21 / 16 : ℚ))
def literal_t266 : ℚ × ℚ := ((-10603331153 / 31250000000 : ℚ), (11 / 8 : ℚ))
def literal_t265 : ℚ × ℚ := ((10603331153 / 31250000000 : ℚ), (43 / 32 : ℚ))
def literal_t264 : ℚ × ℚ := ((-10299833703 / 31250000000 : ℚ), (45 / 32 : ℚ))
def literal_t263 : ℚ × ℚ := ((10299833703 / 31250000000 : ℚ), (11 / 8 : ℚ))
def literal_t262 : ℚ × ℚ := ((-10012805771 / 31250000000 : ℚ), (23 / 16 : ℚ))
def literal_t261 : ℚ × ℚ := ((10012805771 / 31250000000 : ℚ), (45 / 32 : ℚ))
def literal_t260 : ℚ × ℚ := ((-9740939121 / 31250000000 : ℚ), (47 / 32 : ℚ))
def literal_t259 : ℚ × ℚ := ((9740939121 / 31250000000 : ℚ), (23 / 16 : ℚ))
def literal_t258 : ℚ × ℚ := ((-1185346727 / 3906250000 : ℚ), (3 / 2 : ℚ))
def literal_t257 : ℚ × ℚ := ((1185346727 / 3906250000 : ℚ), (47 / 32 : ℚ))
def literal_t256 : ℚ × ℚ := ((-1154669411 / 3906250000 : ℚ), (49 / 32 : ℚ))
def literal_t255 : ℚ × ℚ := ((1154669411 / 3906250000 : ℚ), (3 / 2 : ℚ))
def literal_t254 : ℚ × ℚ := ((-900325069 / 3125000000 : ℚ), (25 / 16 : ℚ))
def literal_t253 : ℚ × ℚ := ((900325069 / 3125000000 : ℚ), (49 / 32 : ℚ))
def literal_t252 : ℚ × ℚ := ((-68593459 / 244140625 : ℚ), (51 / 32 : ℚ))
def literal_t251 : ℚ × ℚ := ((68593459 / 244140625 : ℚ), (25 / 16 : ℚ))
def literal_t250 : ℚ × ℚ := ((-8566513061 / 31250000000 : ℚ), (13 / 8 : ℚ))
def literal_t249 : ℚ × ℚ := ((8566513061 / 31250000000 : ℚ), (51 / 32 : ℚ))
def literal_t248 : ℚ × ℚ := ((-8362328703 / 31250000000 : ℚ), (53 / 32 : ℚ))
def literal_t247 : ℚ × ℚ := ((8362328703 / 31250000000 : ℚ), (13 / 8 : ℚ))
def literal_t246 : ℚ × ℚ := ((-255205137 / 976562500 : ℚ), (27 / 16 : ℚ))
def literal_t245 : ℚ × ℚ := ((255205137 / 976562500 : ℚ), (53 / 32 : ℚ))
def literal_t244 : ℚ × ℚ := ((-7978644017 / 31250000000 : ℚ), (55 / 32 : ℚ))
def literal_t243 : ℚ × ℚ := ((7978644017 / 31250000000 : ℚ), (27 / 16 : ℚ))
def literal_t242 : ℚ × ℚ := ((-3899134633 / 15625000000 : ℚ), (7 / 4 : ℚ))
def literal_t241 : ℚ × ℚ := ((3899134633 / 15625000000 : ℚ), (55 / 32 : ℚ))
def literal_t240 : ℚ × ℚ := ((-7624654059 / 31250000000 : ℚ), (57 / 32 : ℚ))
def literal_t239 : ℚ × ℚ := ((7624654059 / 31250000000 : ℚ), (7 / 4 : ℚ))
def literal_t238 : ℚ × ℚ := ((-7457436163 / 31250000000 : ℚ), (29 / 16 : ℚ))
def literal_t237 : ℚ × ℚ := ((7457436163 / 31250000000 : ℚ), (57 / 32 : ℚ))
def literal_t236 : ℚ × ℚ := ((-291849151 / 1250000000 : ℚ), (59 / 32 : ℚ))
def literal_t235 : ℚ × ℚ := ((291849151 / 1250000000 : ℚ), (29 / 16 : ℚ))
def literal_t234 : ℚ × ℚ := ((-7140755089 / 31250000000 : ℚ), (15 / 8 : ℚ))
def literal_t233 : ℚ × ℚ := ((7140755089 / 31250000000 : ℚ), (59 / 32 : ℚ))
def literal_t232 : ℚ × ℚ := ((-55925403 / 250000000 : ℚ), (61 / 32 : ℚ))
def literal_t231 : ℚ × ℚ := ((55925403 / 250000000 : ℚ), (15 / 8 : ℚ))
def literal_t230 : ℚ × ℚ := ((-6845503299 / 31250000000 : ℚ), (31 / 16 : ℚ))
def literal_t229 : ℚ × ℚ := ((6845503299 / 31250000000 : ℚ), (61 / 32 : ℚ))
def literal_t228 : ℚ × ℚ := ((-6704896467 / 31250000000 : ℚ), (63 / 32 : ℚ))
def literal_t227 : ℚ × ℚ := ((6704896467 / 31250000000 : ℚ), (31 / 16 : ℚ))
def literal_t226 : ℚ × ℚ := ((-1642188431 / 7812500000 : ℚ), (2 / 1 : ℚ))
def literal_t225 : ℚ × ℚ := ((1642188431 / 7812500000 : ℚ), (63 / 32 : ℚ))
def literal_t224 : ℚ × ℚ := ((-3218525791 / 15625000000 : ℚ), (65 / 32 : ℚ))
def literal_t223 : ℚ × ℚ := ((3218525791 / 15625000000 : ℚ), (2 / 1 : ℚ))
def literal_t222 : ℚ × ℚ := ((-6309231147 / 31250000000 : ℚ), (33 / 16 : ℚ))
def literal_t221 : ℚ × ℚ := ((6309231147 / 31250000000 : ℚ), (65 / 32 : ℚ))
def literal_t220 : ℚ × ℚ := ((-386572601 / 1953125000 : ℚ), (67 / 32 : ℚ))
def literal_t219 : ℚ × ℚ := ((386572601 / 1953125000 : ℚ), (33 / 16 : ℚ))
def literal_t218 : ℚ × ℚ := ((-606453571 / 3125000000 : ℚ), (17 / 8 : ℚ))
def literal_t217 : ℚ × ℚ := ((606453571 / 3125000000 : ℚ), (67 / 32 : ℚ))
def literal_t216 : ℚ × ℚ := ((-743429969 / 3906250000 : ℚ), (69 / 32 : ℚ))
def literal_t215 : ℚ × ℚ := ((743429969 / 3906250000 : ℚ), (17 / 8 : ℚ))
def literal_t214 : ℚ × ℚ := ((-5833452793 / 31250000000 : ℚ), (35 / 16 : ℚ))
def literal_t213 : ℚ × ℚ := ((5833452793 / 31250000000 : ℚ), (69 / 32 : ℚ))
def literal_t212 : ℚ × ℚ := ((-2861204081 / 15625000000 : ℚ), (71 / 32 : ℚ))
def literal_t211 : ℚ × ℚ := ((2861204081 / 15625000000 : ℚ), (35 / 16 : ℚ))
def literal_t210 : ℚ × ℚ := ((-2807165027 / 15625000000 : ℚ), (9 / 4 : ℚ))
def literal_t209 : ℚ × ℚ := ((2807165027 / 15625000000 : ℚ), (71 / 32 : ℚ))
def literal_t208 : ℚ × ℚ := ((-1377267607 / 7812500000 : ℚ), (73 / 32 : ℚ))
def literal_t207 : ℚ × ℚ := ((1377267607 / 7812500000 : ℚ), (9 / 4 : ℚ))
def literal_t206 : ℚ × ℚ := ((-5406297479 / 31250000000 : ℚ), (37 / 16 : ℚ))
def literal_t205 : ℚ × ℚ := ((5406297479 / 31250000000 : ℚ), (73 / 32 : ℚ))
def literal_t204 : ℚ × ℚ := ((-2653025623 / 15625000000 : ℚ), (75 / 32 : ℚ))
def literal_t203 : ℚ × ℚ := ((2653025623 / 15625000000 : ℚ), (37 / 16 : ℚ))
def literal_t202 : ℚ × ℚ := ((-2604102841 / 15625000000 : ℚ), (19 / 8 : ℚ))
def literal_t201 : ℚ × ℚ := ((2604102841 / 15625000000 : ℚ), (75 / 32 : ℚ))
def literal_t200 : ℚ × ℚ := ((-39942472 / 244140625 : ℚ), (77 / 32 : ℚ))
def literal_t199 : ℚ × ℚ := ((39942472 / 244140625 : ℚ), (19 / 8 : ℚ))
def literal_t198 : ℚ × ℚ := ((-5019101081 / 31250000000 : ℚ), (39 / 16 : ℚ))
def literal_t197 : ℚ × ℚ := ((5019101081 / 31250000000 : ℚ), (77 / 32 : ℚ))
def literal_t196 : ℚ × ℚ := ((-2463888191 / 15625000000 : ℚ), (79 / 32 : ℚ))
def literal_t195 : ℚ × ℚ := ((2463888191 / 15625000000 : ℚ), (39 / 16 : ℚ))
def literal_t194 : ℚ × ℚ := ((-4838267629 / 31250000000 : ℚ), (5 / 2 : ℚ))
def literal_t193 : ℚ × ℚ := ((4838267629 / 31250000000 : ℚ), (79 / 32 : ℚ))
def literal_t192 : ℚ × ℚ := ((-148459867 / 976562500 : ℚ), (81 / 32 : ℚ))
def literal_t191 : ℚ × ℚ := ((148459867 / 976562500 : ℚ), (5 / 2 : ℚ))
def literal_t190 : ℚ × ℚ := ((-1166241953 / 7812500000 : ℚ), (41 / 16 : ℚ))
def literal_t189 : ℚ × ℚ := ((1166241953 / 7812500000 : ℚ), (81 / 32 : ℚ))
def literal_t188 : ℚ × ℚ := ((-286299607 / 1953125000 : ℚ), (83 / 32 : ℚ))
def literal_t187 : ℚ × ℚ := ((286299607 / 1953125000 : ℚ), (41 / 16 : ℚ))
def literal_t186 : ℚ × ℚ := ((-4498454109 / 31250000000 : ℚ), (21 / 8 : ℚ))
def literal_t185 : ℚ × ℚ := ((4498454109 / 31250000000 : ℚ), (83 / 32 : ℚ))
def literal_t184 : ℚ × ℚ := ((-5521843 / 39062500 : ℚ), (85 / 32 : ℚ))
def literal_t183 : ℚ × ℚ := ((5521843 / 39062500 : ℚ), (21 / 8 : ℚ))
def literal_t182 : ℚ × ℚ := ((-4338020971 / 31250000000 : ℚ), (43 / 16 : ℚ))
def literal_t181 : ℚ × ℚ := ((4338020971 / 31250000000 : ℚ), (85 / 32 : ℚ))
def literal_t180 : ℚ × ℚ := ((-4259981483 / 31250000000 : ℚ), (87 / 32 : ℚ))
def literal_t179 : ℚ × ℚ := ((4259981483 / 31250000000 : ℚ), (43 / 16 : ℚ))
def literal_t178 : ℚ × ℚ := ((-1045850709 / 7812500000 : ℚ), (11 / 4 : ℚ))
def literal_t177 : ℚ × ℚ := ((1045850709 / 7812500000 : ℚ), (87 / 32 : ℚ))
def literal_t176 : ℚ × ℚ := ((-205404861 / 1562500000 : ℚ), (89 / 32 : ℚ))
def literal_t175 : ℚ × ℚ := ((205404861 / 1562500000 : ℚ), (11 / 4 : ℚ))
def literal_t174 : ℚ × ℚ := ((-1008504937 / 7812500000 : ℚ), (45 / 16 : ℚ))
def literal_t173 : ℚ × ℚ := ((1008504937 / 7812500000 : ℚ), (89 / 32 : ℚ))
def literal_t172 : ℚ × ℚ := ((-3961156987 / 31250000000 : ℚ), (91 / 32 : ℚ))
def literal_t171 : ℚ × ℚ := ((3961156987 / 31250000000 : ℚ), (45 / 16 : ℚ))
def literal_t170 : ℚ × ℚ := ((-1944685613 / 15625000000 : ℚ), (23 / 8 : ℚ))
def literal_t169 : ℚ × ℚ := ((1944685613 / 15625000000 : ℚ), (91 / 32 : ℚ))
def literal_t168 : ℚ × ℚ := ((-763740309 / 6250000000 : ℚ), (93 / 32 : ℚ))
def literal_t167 : ℚ × ℚ := ((763740309 / 6250000000 : ℚ), (23 / 8 : ℚ))
def literal_t166 : ℚ × ℚ := ((-1874520921 / 15625000000 : ℚ), (47 / 16 : ℚ))
def literal_t165 : ℚ × ℚ := ((1874520921 / 15625000000 : ℚ), (93 / 32 : ℚ))
def literal_t164 : ℚ × ℚ := ((-18401461 / 156250000 : ℚ), (95 / 32 : ℚ))
def literal_t163 : ℚ × ℚ := ((18401461 / 156250000 : ℚ), (47 / 16 : ℚ))
def literal_t162 : ℚ × ℚ := ((-903136607 / 7812500000 : ℚ), (3 / 1 : ℚ))
def literal_t161 : ℚ × ℚ := ((903136607 / 7812500000 : ℚ), (95 / 32 : ℚ))
def literal_t160 : ℚ × ℚ := ((-1772862247 / 15625000000 : ℚ), (97 / 32 : ℚ))
def literal_t159 : ℚ × ℚ := ((1772862247 / 15625000000 : ℚ), (3 / 1 : ℚ))
def literal_t158 : ℚ × ℚ := ((-3479731579 / 31250000000 : ℚ), (49 / 16 : ℚ))
def literal_t157 : ℚ × ℚ := ((3479731579 / 31250000000 : ℚ), (97 / 32 : ℚ))
def literal_t156 : ℚ × ℚ := ((-3414568279 / 31250000000 : ℚ), (99 / 32 : ℚ))
def literal_t155 : ℚ × ℚ := ((3414568279 / 31250000000 : ℚ), (49 / 16 : ℚ))
def literal_t154 : ℚ × ℚ := ((-3350160369 / 31250000000 : ℚ), (25 / 8 : ℚ))
def literal_t153 : ℚ × ℚ := ((3350160369 / 31250000000 : ℚ), (99 / 32 : ℚ))
def literal_t152 : ℚ × ℚ := ((-1643244427 / 15625000000 : ℚ), (101 / 32 : ℚ))
def literal_t151 : ℚ × ℚ := ((1643244427 / 15625000000 : ℚ), (25 / 8 : ℚ))
def literal_t150 : ℚ × ℚ := ((-3223492599 / 31250000000 : ℚ), (51 / 16 : ℚ))
def literal_t149 : ℚ × ℚ := ((3223492599 / 31250000000 : ℚ), (101 / 32 : ℚ))
def literal_t148 : ℚ × ℚ := ((-3161153137 / 31250000000 : ℚ), (103 / 32 : ℚ))
def literal_t147 : ℚ × ℚ := ((3161153137 / 31250000000 : ℚ), (51 / 16 : ℚ))
def literal_t146 : ℚ × ℚ := ((-3099411319 / 31250000000 : ℚ), (13 / 4 : ℚ))
def literal_t145 : ℚ × ℚ := ((3099411319 / 31250000000 : ℚ), (103 / 32 : ℚ))
def literal_t144 : ℚ × ℚ := ((-607647231 / 6250000000 : ℚ), (105 / 32 : ℚ))
def literal_t143 : ℚ × ℚ := ((607647231 / 6250000000 : ℚ), (13 / 4 : ℚ))
def literal_t142 : ℚ × ℚ := ((-186099377 / 1953125000 : ℚ), (53 / 16 : ℚ))
def literal_t141 : ℚ × ℚ := ((186099377 / 1953125000 : ℚ), (105 / 32 : ℚ))
def literal_t140 : ℚ × ℚ := ((-2917428707 / 31250000000 : ℚ), (107 / 32 : ℚ))
def literal_t139 : ℚ × ℚ := ((2917428707 / 31250000000 : ℚ), (53 / 16 : ℚ))
def literal_t138 : ℚ × ℚ := ((-571543037 / 6250000000 : ℚ), (27 / 8 : ℚ))
def literal_t137 : ℚ × ℚ := ((571543037 / 6250000000 : ℚ), (107 / 32 : ℚ))
def literal_t136 : ℚ × ℚ := ((-699609087 / 7812500000 : ℚ), (109 / 32 : ℚ))
def literal_t135 : ℚ × ℚ := ((699609087 / 7812500000 : ℚ), (27 / 8 : ℚ))
def literal_t134 : ℚ × ℚ := ((-1369800247 / 15625000000 : ℚ), (55 / 16 : ℚ))
def literal_t133 : ℚ × ℚ := ((1369800247 / 15625000000 : ℚ), (109 / 32 : ℚ))
def literal_t132 : ℚ × ℚ := ((-536222323 / 6250000000 : ℚ), (111 / 32 : ℚ))
def literal_t131 : ℚ × ℚ := ((536222323 / 6250000000 : ℚ), (55 / 16 : ℚ))
def literal_t130 : ℚ × ℚ := ((-2622933203 / 31250000000 : ℚ), (7 / 2 : ℚ))
def literal_t129 : ℚ × ℚ := ((2622933203 / 31250000000 : ℚ), (111 / 32 : ℚ))
def literal_t128 : ℚ × ℚ := ((-320624723 / 3906250000 : ℚ), (113 / 32 : ℚ))
def literal_t127 : ℚ × ℚ := ((320624723 / 3906250000 : ℚ), (7 / 2 : ℚ))
def literal_t126 : ℚ × ℚ := ((-250728439 / 3125000000 : ℚ), (57 / 16 : ℚ))
def literal_t125 : ℚ × ℚ := ((250728439 / 3125000000 : ℚ), (113 / 32 : ℚ))
def literal_t124 : ℚ × ℚ := ((-612439759 / 7812500000 : ℚ), (115 / 32 : ℚ))
def literal_t123 : ℚ × ℚ := ((612439759 / 7812500000 : ℚ), (57 / 16 : ℚ))
def literal_t122 : ℚ × ℚ := ((-2392343463 / 31250000000 : ℚ), (29 / 8 : ℚ))
def literal_t121 : ℚ × ℚ := ((2392343463 / 31250000000 : ℚ), (115 / 32 : ℚ))
def literal_t120 : ℚ × ℚ := ((-2335034553 / 31250000000 : ℚ), (117 / 32 : ℚ))
def literal_t119 : ℚ × ℚ := ((2335034553 / 31250000000 : ℚ), (29 / 8 : ℚ))
def literal_t118 : ℚ × ℚ := ((-227784221 / 3125000000 : ℚ), (59 / 16 : ℚ))
def literal_t117 : ℚ × ℚ := ((227784221 / 3125000000 : ℚ), (117 / 32 : ℚ))
def literal_t116 : ℚ × ℚ := ((-2220620731 / 31250000000 : ℚ), (119 / 32 : ℚ))
def literal_t115 : ℚ × ℚ := ((2220620731 / 31250000000 : ℚ), (59 / 16 : ℚ))
def literal_t114 : ℚ × ℚ := ((-135212911 / 1953125000 : ℚ), (15 / 4 : ℚ))
def literal_t113 : ℚ × ℚ := ((135212911 / 1953125000 : ℚ), (119 / 32 : ℚ))
def literal_t112 : ℚ × ℚ := ((-1053042247 / 15625000000 : ℚ), (121 / 32 : ℚ))
def literal_t111 : ℚ × ℚ := ((1053042247 / 15625000000 : ℚ), (15 / 4 : ℚ))
def literal_t110 : ℚ × ℚ := ((-409722889 / 6250000000 : ℚ), (61 / 16 : ℚ))
def literal_t109 : ℚ × ℚ := ((409722889 / 6250000000 : ℚ), (121 / 32 : ℚ))
def literal_t108 : ℚ × ℚ := ((-995451943 / 15625000000 : ℚ), (123 / 32 : ℚ))
def literal_t107 : ℚ × ℚ := ((995451943 / 15625000000 : ℚ), (61 / 16 : ℚ))
def literal_t106 : ℚ × ℚ := ((-1932880867 / 31250000000 : ℚ), (31 / 8 : ℚ))
def literal_t105 : ℚ × ℚ := ((1932880867 / 31250000000 : ℚ), (123 / 32 : ℚ))
def literal_t104 : ℚ × ℚ := ((-1874505729 / 31250000000 : ℚ), (125 / 32 : ℚ))
def literal_t103 : ℚ × ℚ := ((1874505729 / 31250000000 : ℚ), (31 / 8 : ℚ))
def literal_t102 : ℚ × ℚ := ((-1815741823 / 31250000000 : ℚ), (63 / 16 : ℚ))
def literal_t101 : ℚ × ℚ := ((1815741823 / 31250000000 : ℚ), (125 / 32 : ℚ))
def literal_t100 : ℚ × ℚ := ((-27443519 / 488281250 : ℚ), (127 / 32 : ℚ))
def literal_t099 : ℚ × ℚ := ((27443519 / 488281250 : ℚ), (63 / 16 : ℚ))
def literal_t098 : ℚ × ℚ := ((-1696458343 / 31250000000 : ℚ), (4 / 1 : ℚ))
def literal_t097 : ℚ × ℚ := ((1696458343 / 31250000000 : ℚ), (127 / 32 : ℚ))
def literal_t096 : ℚ × ℚ := ((-408921827 / 7812500000 : ℚ), (129 / 32 : ℚ))
def literal_t095 : ℚ × ℚ := ((408921827 / 7812500000 : ℚ), (4 / 1 : ℚ))
def literal_t094 : ℚ × ℚ := ((-787082903 / 15625000000 : ℚ), (65 / 16 : ℚ))
def literal_t093 : ℚ × ℚ := ((787082903 / 15625000000 : ℚ), (129 / 32 : ℚ))
def literal_t092 : ℚ × ℚ := ((-1511493831 / 31250000000 : ℚ), (131 / 32 : ℚ))
def literal_t091 : ℚ × ℚ := ((1511493831 / 31250000000 : ℚ), (65 / 16 : ℚ))
def literal_t090 : ℚ × ℚ := ((-1447642731 / 31250000000 : ℚ), (33 / 8 : ℚ))
def literal_t089 : ℚ × ℚ := ((1447642731 / 31250000000 : ℚ), (131 / 32 : ℚ))
def literal_t088 : ℚ × ℚ := ((-69117659 / 1562500000 : ℚ), (133 / 32 : ℚ))
def literal_t087 : ℚ × ℚ := ((69117659 / 1562500000 : ℚ), (33 / 8 : ℚ))
def literal_t086 : ℚ × ℚ := ((-1315329709 / 31250000000 : ℚ), (67 / 16 : ℚ))
def literal_t085 : ℚ × ℚ := ((1315329709 / 31250000000 : ℚ), (133 / 32 : ℚ))
def literal_t084 : ℚ × ℚ := ((-4985417 / 125000000 : ℚ), (135 / 32 : ℚ))
def literal_t083 : ℚ × ℚ := ((4985417 / 125000000 : ℚ), (67 / 16 : ℚ))
def literal_t082 : ℚ × ℚ := ((-587446879 / 15625000000 : ℚ), (17 / 4 : ℚ))
def literal_t081 : ℚ × ℚ := ((587446879 / 15625000000 : ℚ), (135 / 32 : ℚ))
def literal_t080 : ℚ × ℚ := ((-550228087 / 15625000000 : ℚ), (137 / 32 : ℚ))
def literal_t079 : ℚ × ℚ := ((550228087 / 15625000000 : ℚ), (17 / 4 : ℚ))
def literal_t078 : ℚ × ℚ := ((-20448683 / 625000000 : ℚ), (69 / 16 : ℚ))
def literal_t077 : ℚ × ℚ := ((20448683 / 625000000 : ℚ), (137 / 32 : ℚ))
def literal_t076 : ℚ × ℚ := ((-18794697 / 625000000 : ℚ), (139 / 32 : ℚ))
def literal_t075 : ℚ × ℚ := ((18794697 / 625000000 : ℚ), (69 / 16 : ℚ))
def literal_t074 : ℚ × ℚ := ((-85110663 / 3125000000 : ℚ), (35 / 8 : ℚ))
def literal_t073 : ℚ × ℚ := ((85110663 / 3125000000 : ℚ), (139 / 32 : ℚ))
def literal_t072 : ℚ × ℚ := ((-75444591 / 3125000000 : ℚ), (141 / 32 : ℚ))
def literal_t071 : ℚ × ℚ := ((75444591 / 3125000000 : ℚ), (35 / 8 : ℚ))
def literal_t070 : ℚ × ℚ := ((-25856621 / 1250000000 : ℚ), (71 / 16 : ℚ))
def literal_t069 : ℚ × ℚ := ((25856621 / 1250000000 : ℚ), (141 / 32 : ℚ))
def literal_t068 : ℚ × ℚ := ((-129412353 / 7812500000 : ℚ), (143 / 32 : ℚ))
def literal_t067 : ℚ × ℚ := ((129412353 / 7812500000 : ℚ), (71 / 16 : ℚ))
def literal_t066 : ℚ × ℚ := ((-366287711 / 31250000000 : ℚ), (9 / 2 : ℚ))
def literal_t065 : ℚ × ℚ := ((366287711 / 31250000000 : ℚ), (143 / 32 : ℚ))
def literal_t064 : ℚ × ℚ := ((0 / 1 : ℚ), (145 / 32 : ℚ))
def literal_t063 : ℚ × ℚ := ((0 / 1 : ℚ), (9 / 2 : ℚ))
def literal_t062 : ℚ × ℚ := ((0 / 1 : ℚ), (73 / 16 : ℚ))
def literal_t061 : ℚ × ℚ := ((0 / 1 : ℚ), (145 / 32 : ℚ))
def literal_t060 : ℚ × ℚ := ((0 / 1 : ℚ), (147 / 32 : ℚ))
def literal_t059 : ℚ × ℚ := ((0 / 1 : ℚ), (73 / 16 : ℚ))
def literal_t058 : ℚ × ℚ := ((0 / 1 : ℚ), (37 / 8 : ℚ))
def literal_t057 : ℚ × ℚ := ((0 / 1 : ℚ), (147 / 32 : ℚ))
def literal_t056 : ℚ × ℚ := ((0 / 1 : ℚ), (149 / 32 : ℚ))
def literal_t055 : ℚ × ℚ := ((0 / 1 : ℚ), (37 / 8 : ℚ))
def literal_t054 : ℚ × ℚ := ((0 / 1 : ℚ), (75 / 16 : ℚ))
def literal_t053 : ℚ × ℚ := ((0 / 1 : ℚ), (149 / 32 : ℚ))
def literal_t052 : ℚ × ℚ := ((0 / 1 : ℚ), (151 / 32 : ℚ))
def literal_t051 : ℚ × ℚ := ((0 / 1 : ℚ), (75 / 16 : ℚ))
def literal_t050 : ℚ × ℚ := ((0 / 1 : ℚ), (19 / 4 : ℚ))
def literal_t049 : ℚ × ℚ := ((0 / 1 : ℚ), (151 / 32 : ℚ))
def literal_t048 : ℚ × ℚ := ((0 / 1 : ℚ), (153 / 32 : ℚ))
def literal_t047 : ℚ × ℚ := ((0 / 1 : ℚ), (19 / 4 : ℚ))
def literal_t046 : ℚ × ℚ := ((0 / 1 : ℚ), (77 / 16 : ℚ))
def literal_t045 : ℚ × ℚ := ((0 / 1 : ℚ), (153 / 32 : ℚ))
def literal_t044 : ℚ × ℚ := ((0 / 1 : ℚ), (155 / 32 : ℚ))
def literal_t043 : ℚ × ℚ := ((0 / 1 : ℚ), (77 / 16 : ℚ))
def literal_t042 : ℚ × ℚ := ((0 / 1 : ℚ), (39 / 8 : ℚ))
def literal_t041 : ℚ × ℚ := ((0 / 1 : ℚ), (155 / 32 : ℚ))
def literal_t040 : ℚ × ℚ := ((0 / 1 : ℚ), (157 / 32 : ℚ))
def literal_t039 : ℚ × ℚ := ((0 / 1 : ℚ), (39 / 8 : ℚ))
def literal_t038 : ℚ × ℚ := ((0 / 1 : ℚ), (79 / 16 : ℚ))
def literal_t037 : ℚ × ℚ := ((0 / 1 : ℚ), (157 / 32 : ℚ))
def literal_t036 : ℚ × ℚ := ((0 / 1 : ℚ), (159 / 32 : ℚ))
def literal_t035 : ℚ × ℚ := ((0 / 1 : ℚ), (79 / 16 : ℚ))
def literal_t034 : ℚ × ℚ := ((0 / 1 : ℚ), (5 / 1 : ℚ))
def literal_t033 : ℚ × ℚ := ((0 / 1 : ℚ), (159 / 32 : ℚ))
def literal_t032 : ℚ × ℚ := ((0 / 1 : ℚ), (161 / 32 : ℚ))
def literal_t031 : ℚ × ℚ := ((0 / 1 : ℚ), (5 / 1 : ℚ))
def literal_t030 : ℚ × ℚ := ((0 / 1 : ℚ), (81 / 16 : ℚ))
def literal_t029 : ℚ × ℚ := ((0 / 1 : ℚ), (161 / 32 : ℚ))
def literal_t028 : ℚ × ℚ := ((0 / 1 : ℚ), (163 / 32 : ℚ))
def literal_t027 : ℚ × ℚ := ((0 / 1 : ℚ), (81 / 16 : ℚ))
def literal_t026 : ℚ × ℚ := ((0 / 1 : ℚ), (41 / 8 : ℚ))
def literal_t025 : ℚ × ℚ := ((0 / 1 : ℚ), (163 / 32 : ℚ))
def literal_t024 : ℚ × ℚ := ((0 / 1 : ℚ), (165 / 32 : ℚ))
def literal_t023 : ℚ × ℚ := ((0 / 1 : ℚ), (41 / 8 : ℚ))
def literal_t022 : ℚ × ℚ := ((0 / 1 : ℚ), (83 / 16 : ℚ))
def literal_t021 : ℚ × ℚ := ((0 / 1 : ℚ), (165 / 32 : ℚ))
def literal_t020 : ℚ × ℚ := ((0 / 1 : ℚ), (167 / 32 : ℚ))
def literal_t019 : ℚ × ℚ := ((0 / 1 : ℚ), (83 / 16 : ℚ))
def literal_t018 : ℚ × ℚ := ((0 / 1 : ℚ), (21 / 4 : ℚ))
def literal_t017 : ℚ × ℚ := ((0 / 1 : ℚ), (167 / 32 : ℚ))
def literal_t016 : ℚ × ℚ := ((0 / 1 : ℚ), (169 / 32 : ℚ))
def literal_t015 : ℚ × ℚ := ((0 / 1 : ℚ), (21 / 4 : ℚ))
def literal_t014 : ℚ × ℚ := ((0 / 1 : ℚ), (85 / 16 : ℚ))
def literal_t013 : ℚ × ℚ := ((0 / 1 : ℚ), (169 / 32 : ℚ))
def literal_t012 : ℚ × ℚ := ((0 / 1 : ℚ), (171 / 32 : ℚ))
def literal_t011 : ℚ × ℚ := ((0 / 1 : ℚ), (85 / 16 : ℚ))
def literal_t010 : ℚ × ℚ := ((0 / 1 : ℚ), (43 / 8 : ℚ))
def literal_t009 : ℚ × ℚ := ((0 / 1 : ℚ), (171 / 32 : ℚ))
def literal_t008 : ℚ × ℚ := ((0 / 1 : ℚ), (173 / 32 : ℚ))
def literal_t007 : ℚ × ℚ := ((0 / 1 : ℚ), (43 / 8 : ℚ))
def literal_t006 : ℚ × ℚ := ((0 / 1 : ℚ), (87 / 16 : ℚ))
def literal_t005 : ℚ × ℚ := ((0 / 1 : ℚ), (173 / 32 : ℚ))
def literal_t004 : ℚ × ℚ := ((0 / 1 : ℚ), (175 / 32 : ℚ))
def literal_t003 : ℚ × ℚ := ((0 / 1 : ℚ), (87 / 16 : ℚ))
def literal_t002 : ℚ × ℚ := ((0 / 1 : ℚ), (11 / 2 : ℚ))
def literal_t001 : ℚ × ℚ := ((0 / 1 : ℚ), (175 / 32 : ℚ))

def basePair000 : List (ℚ × ℚ) := [(1, -(1 / 4)), (-1, -(5 / 4))]
def baseLiteral000 : List (ℚ × ℚ) := [literal_t390, literal_t389]
theorem base_eq000 : basePair000 = baseLiteral000 := by
  simp only [basePair000, baseLiteral000, literal_t390, literal_t389, div_one, neg_div]

def basePair001 : List (ℚ × ℚ) := [(1, 0), (-1, -2)]
def baseLiteral001 : List (ℚ × ℚ) := [literal_t388, literal_t387]
theorem base_eq001 : basePair001 = baseLiteral001 := by
  simp only [basePair001, baseLiteral001, literal_t388, literal_t387, div_one, neg_div]

def basePair002 : List (ℚ × ℚ) := [(-1, 1 / 2), (1, 0)]
def baseLiteral002 : List (ℚ × ℚ) := [literal_t386, literal_t385]
theorem base_eq002 : basePair002 = baseLiteral002 := by
  simp only [basePair002, baseLiteral002, literal_t386, literal_t385, div_one, neg_div]

def baseLiteral : List (ℚ × ℚ) := (baseLiteral000 ++ (baseLiteral001 ++ (baseLiteral002 ++ [])))
theorem base_eq : baseTerms = baseLiteral := by
  change (basePair000 ++ (basePair001 ++ (basePair002 ++ []))) = baseLiteral
  exact (congrArg₂ List.append base_eq000 (congrArg₂ List.append base_eq001 (congrArg₂ List.append base_eq002 (rfl : ([] : List (ℚ × ℚ)) = []))))

def pinPair (j : ℕ) : List (ℚ × ℚ) :=
  [(-2 * rhoP j, -(1 / 4 + (j : ℚ) / 32)), (2 * rhoP j, -(1 / 4 + ((j + 1 : ℕ) : ℚ) / 32))]

def pinLiteral000 : List (ℚ × ℚ) := [literal_t384, literal_t383]
theorem pin_eq000 : pinPair 0 = pinLiteral000 := Root127CrossMultiplyRollout.pin000_pair

def pinLiteral001 : List (ℚ × ℚ) := [literal_t382, literal_t381]
theorem pin_eq001 : pinPair 1 = pinLiteral001 := Root127CrossMultiplyRollout.pin001_pair

def pinLiteral002 : List (ℚ × ℚ) := [literal_t380, literal_t379]
theorem pin_eq002 : pinPair 2 = pinLiteral002 := Root127CrossMultiplyRollout.pin002_pair

def pinLiteral003 : List (ℚ × ℚ) := [literal_t378, literal_t377]
theorem pin_eq003 : pinPair 3 = pinLiteral003 := Root127CrossMultiplyRollout.pin003_pair

def pinLiteral004 : List (ℚ × ℚ) := [literal_t376, literal_t375]
theorem pin_eq004 : pinPair 4 = pinLiteral004 := Root127CrossMultiplyRollout.pin004_pair

def pinLiteral005 : List (ℚ × ℚ) := [literal_t374, literal_t373]
theorem pin_eq005 : pinPair 5 = pinLiteral005 := Root127CrossMultiplyRollout.pin005_pair

def pinLiteral006 : List (ℚ × ℚ) := [literal_t372, literal_t371]
theorem pin_eq006 : pinPair 6 = pinLiteral006 := Root127CrossMultiplyRollout.pin006_pair

def pinLiteral007 : List (ℚ × ℚ) := [literal_t370, literal_t369]
theorem pin_eq007 : pinPair 7 = pinLiteral007 := Root127CrossMultiplyRollout.pin007_pair

def pinLiteral008 : List (ℚ × ℚ) := [literal_t368, literal_t367]
theorem pin_eq008 : pinPair 8 = pinLiteral008 := Root127CrossMultiplyRollout.pin008_pair

def pinLiteral009 : List (ℚ × ℚ) := [literal_t366, literal_t365]
theorem pin_eq009 : pinPair 9 = pinLiteral009 := Root127CrossMultiplyRollout.pin009_pair

def pinLiteral010 : List (ℚ × ℚ) := [literal_t364, literal_t363]
theorem pin_eq010 : pinPair 10 = pinLiteral010 := Root127CrossMultiplyRollout.pin010_pair

def pinLiteral011 : List (ℚ × ℚ) := [literal_t362, literal_t361]
theorem pin_eq011 : pinPair 11 = pinLiteral011 := Root127CrossMultiplyRollout.pin011_pair

def pinLiteral012 : List (ℚ × ℚ) := [literal_t360, literal_t359]
theorem pin_eq012 : pinPair 12 = pinLiteral012 := Root127CrossMultiplyRollout.pin012_pair

def pinLiteral013 : List (ℚ × ℚ) := [literal_t358, literal_t357]
theorem pin_eq013 : pinPair 13 = pinLiteral013 := Root127CrossMultiplyRollout.pin013_pair

def pinLiteral014 : List (ℚ × ℚ) := [literal_t356, literal_t355]
theorem pin_eq014 : pinPair 14 = pinLiteral014 := Root127CrossMultiplyRollout.pin014_pair

def pinLiteral015 : List (ℚ × ℚ) := [literal_t354, literal_t353]
theorem pin_eq015 : pinPair 15 = pinLiteral015 := Root127CrossMultiplyRollout.pin015_pair

def pinLiteral016 : List (ℚ × ℚ) := [literal_t352, literal_t351]
theorem pin_eq016 : pinPair 16 = pinLiteral016 := Root127CrossMultiplyRollout.pin016_pair

def pinLiteral017 : List (ℚ × ℚ) := [literal_t350, literal_t349]
theorem pin_eq017 : pinPair 17 = pinLiteral017 := Root127CrossMultiplyRollout.pin017_pair

def pinLiteral018 : List (ℚ × ℚ) := [literal_t348, literal_t347]
theorem pin_eq018 : pinPair 18 = pinLiteral018 := Root127CrossMultiplyRollout.pin018_pair

def pinLiteral019 : List (ℚ × ℚ) := [literal_t346, literal_t345]
theorem pin_eq019 : pinPair 19 = pinLiteral019 := Root127CrossMultiplyRollout.pin019_pair

def pinLiteral020 : List (ℚ × ℚ) := [literal_t344, literal_t343]
theorem pin_eq020 : pinPair 20 = pinLiteral020 := Root127CrossMultiplyRollout.pin020_pair

def pinLiteral021 : List (ℚ × ℚ) := [literal_t342, literal_t341]
theorem pin_eq021 : pinPair 21 = pinLiteral021 := Root127CrossMultiplyRollout.pin021_pair

def pinLiteral022 : List (ℚ × ℚ) := [literal_t340, literal_t339]
theorem pin_eq022 : pinPair 22 = pinLiteral022 := Root127CrossMultiplyRollout.pin022_pair

def pinLiteral023 : List (ℚ × ℚ) := [literal_t338, literal_t337]
theorem pin_eq023 : pinPair 23 = pinLiteral023 := Root127CrossMultiplyRollout.pin023_pair

def pinLiteral024 : List (ℚ × ℚ) := [literal_t336, literal_t335]
theorem pin_eq024 : pinPair 24 = pinLiteral024 := Root127CrossMultiplyRollout.pin024_pair

def pinLiteral025 : List (ℚ × ℚ) := [literal_t334, literal_t333]
theorem pin_eq025 : pinPair 25 = pinLiteral025 := Root127CrossMultiplyRollout.pin025_pair

def pinLiteral026 : List (ℚ × ℚ) := [literal_t332, literal_t331]
theorem pin_eq026 : pinPair 26 = pinLiteral026 := Root127CrossMultiplyRollout.pin026_pair

def pinLiteral027 : List (ℚ × ℚ) := [literal_t330, literal_t329]
theorem pin_eq027 : pinPair 27 = pinLiteral027 := Root127CrossMultiplyRollout.pin027_pair

def pinLiteral028 : List (ℚ × ℚ) := [literal_t328, literal_t327]
theorem pin_eq028 : pinPair 28 = pinLiteral028 := Root127CrossMultiplyRollout.pin028_pair

def pinLiteral029 : List (ℚ × ℚ) := [literal_t326, literal_t325]
theorem pin_eq029 : pinPair 29 = pinLiteral029 := Root127CrossMultiplyRollout.pin029_pair

def pinLiteral030 : List (ℚ × ℚ) := [literal_t324, literal_t323]
theorem pin_eq030 : pinPair 30 = pinLiteral030 := Root127CrossMultiplyRollout.pin030_pair

def pinLiteral031 : List (ℚ × ℚ) := [literal_t322, literal_t321]
theorem pin_eq031 : pinPair 31 = pinLiteral031 := Root127CrossMultiplyRollout.pin031_pair

def pinBlock000 {α : Type*} (f : ℕ → List α) : List α :=
  (f 0 ++ (f 1 ++ (f 2 ++ (f 3 ++ (f 4 ++ (f 5 ++ (f 6 ++ (f 7 ++ []))))))))
def pinLiteralBlock000 : List (ℚ × ℚ) :=
  (pinLiteral000 ++ (pinLiteral001 ++ (pinLiteral002 ++ (pinLiteral003 ++ (pinLiteral004 ++ (pinLiteral005 ++ (pinLiteral006 ++ (pinLiteral007 ++ []))))))))
theorem pin_block_eq000 : pinBlock000 pinPair = pinLiteralBlock000 := by
  exact (congrArg₂ List.append pin_eq000 (congrArg₂ List.append pin_eq001 (congrArg₂ List.append pin_eq002 (congrArg₂ List.append pin_eq003 (congrArg₂ List.append pin_eq004 (congrArg₂ List.append pin_eq005 (congrArg₂ List.append pin_eq006 (congrArg₂ List.append pin_eq007 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def pinBlock001 {α : Type*} (f : ℕ → List α) : List α :=
  (f 8 ++ (f 9 ++ (f 10 ++ (f 11 ++ (f 12 ++ (f 13 ++ (f 14 ++ (f 15 ++ []))))))))
def pinLiteralBlock001 : List (ℚ × ℚ) :=
  (pinLiteral008 ++ (pinLiteral009 ++ (pinLiteral010 ++ (pinLiteral011 ++ (pinLiteral012 ++ (pinLiteral013 ++ (pinLiteral014 ++ (pinLiteral015 ++ []))))))))
theorem pin_block_eq001 : pinBlock001 pinPair = pinLiteralBlock001 := by
  exact (congrArg₂ List.append pin_eq008 (congrArg₂ List.append pin_eq009 (congrArg₂ List.append pin_eq010 (congrArg₂ List.append pin_eq011 (congrArg₂ List.append pin_eq012 (congrArg₂ List.append pin_eq013 (congrArg₂ List.append pin_eq014 (congrArg₂ List.append pin_eq015 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def pinBlock002 {α : Type*} (f : ℕ → List α) : List α :=
  (f 16 ++ (f 17 ++ (f 18 ++ (f 19 ++ (f 20 ++ (f 21 ++ (f 22 ++ (f 23 ++ []))))))))
def pinLiteralBlock002 : List (ℚ × ℚ) :=
  (pinLiteral016 ++ (pinLiteral017 ++ (pinLiteral018 ++ (pinLiteral019 ++ (pinLiteral020 ++ (pinLiteral021 ++ (pinLiteral022 ++ (pinLiteral023 ++ []))))))))
theorem pin_block_eq002 : pinBlock002 pinPair = pinLiteralBlock002 := by
  exact (congrArg₂ List.append pin_eq016 (congrArg₂ List.append pin_eq017 (congrArg₂ List.append pin_eq018 (congrArg₂ List.append pin_eq019 (congrArg₂ List.append pin_eq020 (congrArg₂ List.append pin_eq021 (congrArg₂ List.append pin_eq022 (congrArg₂ List.append pin_eq023 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def pinBlock003 {α : Type*} (f : ℕ → List α) : List α :=
  (f 24 ++ (f 25 ++ (f 26 ++ (f 27 ++ (f 28 ++ (f 29 ++ (f 30 ++ (f 31 ++ []))))))))
def pinLiteralBlock003 : List (ℚ × ℚ) :=
  (pinLiteral024 ++ (pinLiteral025 ++ (pinLiteral026 ++ (pinLiteral027 ++ (pinLiteral028 ++ (pinLiteral029 ++ (pinLiteral030 ++ (pinLiteral031 ++ []))))))))
theorem pin_block_eq003 : pinBlock003 pinPair = pinLiteralBlock003 := by
  exact (congrArg₂ List.append pin_eq024 (congrArg₂ List.append pin_eq025 (congrArg₂ List.append pin_eq026 (congrArg₂ List.append pin_eq027 (congrArg₂ List.append pin_eq028 (congrArg₂ List.append pin_eq029 (congrArg₂ List.append pin_eq030 (congrArg₂ List.append pin_eq031 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

theorem pin_range_step000 {α : Type*} (f : ℕ → List α) :
    (List.range 8).flatMap f = (List.range 0).flatMap f ++ pinBlock000 f :=
  range_add8 f 0

theorem pin_range_prefix000 {α : Type*} (f : ℕ → List α) :
    (List.range 8).flatMap f = (pinBlock000 f ++ []) := by
  simpa only [List.range_zero, List.flatMap_nil, List.nil_append, List.append_nil] using pin_range_step000 f

theorem pin_range_step001 {α : Type*} (f : ℕ → List α) :
    (List.range 16).flatMap f = (List.range 8).flatMap f ++ pinBlock001 f :=
  range_add8 f 8

theorem pin_range_prefix001 {α : Type*} (f : ℕ → List α) :
    (List.range 16).flatMap f = (pinBlock000 f ++ (pinBlock001 f ++ [])) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((pin_range_step001 f).trans
      (congrArg (fun xs => xs ++ pinBlock001 f) (pin_range_prefix000 f)))

theorem pin_range_step002 {α : Type*} (f : ℕ → List α) :
    (List.range 24).flatMap f = (List.range 16).flatMap f ++ pinBlock002 f :=
  range_add8 f 16

theorem pin_range_prefix002 {α : Type*} (f : ℕ → List α) :
    (List.range 24).flatMap f = (pinBlock000 f ++ (pinBlock001 f ++ (pinBlock002 f ++ []))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((pin_range_step002 f).trans
      (congrArg (fun xs => xs ++ pinBlock002 f) (pin_range_prefix001 f)))

theorem pin_range_step003 {α : Type*} (f : ℕ → List α) :
    (List.range 32).flatMap f = (List.range 24).flatMap f ++ pinBlock003 f :=
  range_add8 f 24

theorem pin_range_prefix003 {α : Type*} (f : ℕ → List α) :
    (List.range 32).flatMap f = (pinBlock000 f ++ (pinBlock001 f ++ (pinBlock002 f ++ (pinBlock003 f ++ [])))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((pin_range_step003 f).trans
      (congrArg (fun xs => xs ++ pinBlock003 f) (pin_range_prefix002 f)))

def pinLiteral : List (ℚ × ℚ) :=
  (pinLiteralBlock000 ++ (pinLiteralBlock001 ++ (pinLiteralBlock002 ++ (pinLiteralBlock003 ++ []))))

theorem range32_expand {α : Type*} (f : ℕ → List α) :
    (List.range 32).flatMap f = (pinBlock000 f ++ (pinBlock001 f ++ (pinBlock002 f ++ (pinBlock003 f ++ [])))) :=
  pin_range_prefix003 f

theorem pin_eq : pinTerms = pinLiteral := by
  change (List.range 32).flatMap pinPair = pinLiteral
  exact (range32_expand pinPair).trans
    (congrArg₂ List.append pin_block_eq000 (congrArg₂ List.append pin_block_eq001 (congrArg₂ List.append pin_block_eq002 (congrArg₂ List.append pin_block_eq003 (rfl : ([] : List (ℚ × ℚ)) = [])))))

def freqPair (j : ℕ) : List (ℚ × ℚ) :=
  [(-rhoF j, 1 / 2 + ((j + 1 : ℕ) : ℚ) / 32), (rhoF j, 1 / 2 + (j : ℚ) / 32)]

def freqLiteral000 : List (ℚ × ℚ) := [literal_t320, literal_t319]
theorem freq_eq000 : freqPair 0 = freqLiteral000 := Root127CrossMultiplyRollout.freq000_pair

def freqLiteral001 : List (ℚ × ℚ) := [literal_t318, literal_t317]
theorem freq_eq001 : freqPair 1 = freqLiteral001 := Root127CrossMultiplyRollout.freq001_pair

def freqLiteral002 : List (ℚ × ℚ) := [literal_t316, literal_t315]
theorem freq_eq002 : freqPair 2 = freqLiteral002 := Root127CrossMultiplyRollout.freq002_pair

def freqLiteral003 : List (ℚ × ℚ) := [literal_t314, literal_t313]
theorem freq_eq003 : freqPair 3 = freqLiteral003 := Root127CrossMultiplyRollout.freq003_pair

def freqLiteral004 : List (ℚ × ℚ) := [literal_t312, literal_t311]
theorem freq_eq004 : freqPair 4 = freqLiteral004 := Root127CrossMultiplyRollout.freq004_pair

def freqLiteral005 : List (ℚ × ℚ) := [literal_t310, literal_t309]
theorem freq_eq005 : freqPair 5 = freqLiteral005 := Root127CrossMultiplyRollout.freq005_pair

def freqLiteral006 : List (ℚ × ℚ) := [literal_t308, literal_t307]
theorem freq_eq006 : freqPair 6 = freqLiteral006 := Root127CrossMultiplyRollout.freq006_pair

def freqLiteral007 : List (ℚ × ℚ) := [literal_t306, literal_t305]
theorem freq_eq007 : freqPair 7 = freqLiteral007 := Root127CrossMultiplyRollout.freq007_pair

def freqLiteral008 : List (ℚ × ℚ) := [literal_t304, literal_t303]
theorem freq_eq008 : freqPair 8 = freqLiteral008 := Root127CrossMultiplyRollout.freq008_pair

def freqLiteral009 : List (ℚ × ℚ) := [literal_t302, literal_t301]
theorem freq_eq009 : freqPair 9 = freqLiteral009 := Root127CrossMultiplyRollout.freq009_pair

def freqLiteral010 : List (ℚ × ℚ) := [literal_t300, literal_t299]
theorem freq_eq010 : freqPair 10 = freqLiteral010 := Root127CrossMultiplyRollout.freq010_pair

def freqLiteral011 : List (ℚ × ℚ) := [literal_t298, literal_t297]
theorem freq_eq011 : freqPair 11 = freqLiteral011 := Root127CrossMultiplyRollout.freq011_pair

def freqLiteral012 : List (ℚ × ℚ) := [literal_t296, literal_t295]
theorem freq_eq012 : freqPair 12 = freqLiteral012 := Root127CrossMultiplyRollout.freq012_pair

def freqLiteral013 : List (ℚ × ℚ) := [literal_t294, literal_t293]
theorem freq_eq013 : freqPair 13 = freqLiteral013 := Root127CrossMultiplyRollout.freq013_pair

def freqLiteral014 : List (ℚ × ℚ) := [literal_t292, literal_t291]
theorem freq_eq014 : freqPair 14 = freqLiteral014 := Root127CrossMultiplyRollout.freq014_pair

def freqLiteral015 : List (ℚ × ℚ) := [literal_t290, literal_t289]
theorem freq_eq015 : freqPair 15 = freqLiteral015 := Root127CrossMultiplyRollout.freq015_pair

def freqLiteral016 : List (ℚ × ℚ) := [literal_t288, literal_t287]
theorem freq_eq016 : freqPair 16 = freqLiteral016 := Root127CrossMultiplyRollout.freq016_pair

def freqLiteral017 : List (ℚ × ℚ) := [literal_t286, literal_t285]
theorem freq_eq017 : freqPair 17 = freqLiteral017 := Root127CrossMultiplyRollout.freq017_pair

def freqLiteral018 : List (ℚ × ℚ) := [literal_t284, literal_t283]
theorem freq_eq018 : freqPair 18 = freqLiteral018 := Root127CrossMultiplyRollout.freq018_pair

def freqLiteral019 : List (ℚ × ℚ) := [literal_t282, literal_t281]
theorem freq_eq019 : freqPair 19 = freqLiteral019 := Root127CrossMultiplyRollout.freq019_pair

def freqLiteral020 : List (ℚ × ℚ) := [literal_t280, literal_t279]
theorem freq_eq020 : freqPair 20 = freqLiteral020 := Root127CrossMultiplyRollout.freq020_pair

def freqLiteral021 : List (ℚ × ℚ) := [literal_t278, literal_t277]
theorem freq_eq021 : freqPair 21 = freqLiteral021 := Root127CrossMultiplyRollout.freq021_pair

def freqLiteral022 : List (ℚ × ℚ) := [literal_t276, literal_t275]
theorem freq_eq022 : freqPair 22 = freqLiteral022 := Root127CrossMultiplyRollout.freq022_pair

def freqLiteral023 : List (ℚ × ℚ) := [literal_t274, literal_t273]
theorem freq_eq023 : freqPair 23 = freqLiteral023 := Root127CrossMultiplyRollout.freq023_pair

def freqLiteral024 : List (ℚ × ℚ) := [literal_t272, literal_t271]
theorem freq_eq024 : freqPair 24 = freqLiteral024 := Root127CrossMultiplyRollout.freq024_pair

def freqLiteral025 : List (ℚ × ℚ) := [literal_t270, literal_t269]
theorem freq_eq025 : freqPair 25 = freqLiteral025 := Root127CrossMultiplyRollout.freq025_pair

def freqLiteral026 : List (ℚ × ℚ) := [literal_t268, literal_t267]
theorem freq_eq026 : freqPair 26 = freqLiteral026 := Root127CrossMultiplyRollout.freq026_pair

def freqLiteral027 : List (ℚ × ℚ) := [literal_t266, literal_t265]
theorem freq_eq027 : freqPair 27 = freqLiteral027 := Root127CrossMultiplyRollout.freq027_pair

def freqLiteral028 : List (ℚ × ℚ) := [literal_t264, literal_t263]
theorem freq_eq028 : freqPair 28 = freqLiteral028 := Root127CrossMultiplyRollout.freq028_pair

def freqLiteral029 : List (ℚ × ℚ) := [literal_t262, literal_t261]
theorem freq_eq029 : freqPair 29 = freqLiteral029 := Root127CrossMultiplyRollout.freq029_pair

def freqLiteral030 : List (ℚ × ℚ) := [literal_t260, literal_t259]
theorem freq_eq030 : freqPair 30 = freqLiteral030 := Root127CrossMultiplyRollout.freq030_pair

def freqLiteral031 : List (ℚ × ℚ) := [literal_t258, literal_t257]
theorem freq_eq031 : freqPair 31 = freqLiteral031 := Root127CrossMultiplyRollout.freq031_pair

def freqLiteral032 : List (ℚ × ℚ) := [literal_t256, literal_t255]
theorem freq_eq032 : freqPair 32 = freqLiteral032 := Root127CrossMultiplyRollout.freq032_pair

def freqLiteral033 : List (ℚ × ℚ) := [literal_t254, literal_t253]
theorem freq_eq033 : freqPair 33 = freqLiteral033 := Root127CrossMultiplyRollout.freq033_pair

def freqLiteral034 : List (ℚ × ℚ) := [literal_t252, literal_t251]
theorem freq_eq034 : freqPair 34 = freqLiteral034 := Root127CrossMultiplyRollout.freq034_pair

def freqLiteral035 : List (ℚ × ℚ) := [literal_t250, literal_t249]
theorem freq_eq035 : freqPair 35 = freqLiteral035 := Root127CrossMultiplyRollout.freq035_pair

def freqLiteral036 : List (ℚ × ℚ) := [literal_t248, literal_t247]
theorem freq_eq036 : freqPair 36 = freqLiteral036 := Root127CrossMultiplyRollout.freq036_pair

def freqLiteral037 : List (ℚ × ℚ) := [literal_t246, literal_t245]
theorem freq_eq037 : freqPair 37 = freqLiteral037 := Root127CrossMultiplyRollout.freq037_pair

def freqLiteral038 : List (ℚ × ℚ) := [literal_t244, literal_t243]
theorem freq_eq038 : freqPair 38 = freqLiteral038 := Root127CrossMultiplyRollout.freq038_pair

def freqLiteral039 : List (ℚ × ℚ) := [literal_t242, literal_t241]
theorem freq_eq039 : freqPair 39 = freqLiteral039 := Root127CrossMultiplyRollout.freq039_pair

def freqLiteral040 : List (ℚ × ℚ) := [literal_t240, literal_t239]
theorem freq_eq040 : freqPair 40 = freqLiteral040 := Root127CrossMultiplyRollout.freq040_pair

def freqLiteral041 : List (ℚ × ℚ) := [literal_t238, literal_t237]
theorem freq_eq041 : freqPair 41 = freqLiteral041 := Root127CrossMultiplyRollout.freq041_pair

def freqLiteral042 : List (ℚ × ℚ) := [literal_t236, literal_t235]
theorem freq_eq042 : freqPair 42 = freqLiteral042 := Root127CrossMultiplyRollout.freq042_pair

def freqLiteral043 : List (ℚ × ℚ) := [literal_t234, literal_t233]
theorem freq_eq043 : freqPair 43 = freqLiteral043 := Root127CrossMultiplyRollout.freq043_pair

def freqLiteral044 : List (ℚ × ℚ) := [literal_t232, literal_t231]
theorem freq_eq044 : freqPair 44 = freqLiteral044 := Root127CrossMultiplyRollout.freq044_pair

def freqLiteral045 : List (ℚ × ℚ) := [literal_t230, literal_t229]
theorem freq_eq045 : freqPair 45 = freqLiteral045 := Root127CrossMultiplyRollout.freq045_pair

def freqLiteral046 : List (ℚ × ℚ) := [literal_t228, literal_t227]
theorem freq_eq046 : freqPair 46 = freqLiteral046 := Root127CrossMultiplyRollout.freq046_pair

def freqLiteral047 : List (ℚ × ℚ) := [literal_t226, literal_t225]
theorem freq_eq047 : freqPair 47 = freqLiteral047 := Root127CrossMultiplyRollout.freq047_pair

def freqLiteral048 : List (ℚ × ℚ) := [literal_t224, literal_t223]
theorem freq_eq048 : freqPair 48 = freqLiteral048 := Root127CrossMultiplyRollout.freq048_pair

def freqLiteral049 : List (ℚ × ℚ) := [literal_t222, literal_t221]
theorem freq_eq049 : freqPair 49 = freqLiteral049 := Root127CrossMultiplyRollout.freq049_pair

def freqLiteral050 : List (ℚ × ℚ) := [literal_t220, literal_t219]
theorem freq_eq050 : freqPair 50 = freqLiteral050 := Root127CrossMultiplyRollout.freq050_pair

def freqLiteral051 : List (ℚ × ℚ) := [literal_t218, literal_t217]
theorem freq_eq051 : freqPair 51 = freqLiteral051 := Root127CrossMultiplyRollout.freq051_pair

def freqLiteral052 : List (ℚ × ℚ) := [literal_t216, literal_t215]
theorem freq_eq052 : freqPair 52 = freqLiteral052 := Root127CrossMultiplyRollout.freq052_pair

def freqLiteral053 : List (ℚ × ℚ) := [literal_t214, literal_t213]
theorem freq_eq053 : freqPair 53 = freqLiteral053 := Root127CrossMultiplyRollout.freq053_pair

def freqLiteral054 : List (ℚ × ℚ) := [literal_t212, literal_t211]
theorem freq_eq054 : freqPair 54 = freqLiteral054 := Root127CrossMultiplyRollout.freq054_pair

def freqLiteral055 : List (ℚ × ℚ) := [literal_t210, literal_t209]
theorem freq_eq055 : freqPair 55 = freqLiteral055 := Root127CrossMultiplyRollout.freq055_pair

def freqLiteral056 : List (ℚ × ℚ) := [literal_t208, literal_t207]
theorem freq_eq056 : freqPair 56 = freqLiteral056 := Root127CrossMultiplyRollout.freq056_pair

def freqLiteral057 : List (ℚ × ℚ) := [literal_t206, literal_t205]
theorem freq_eq057 : freqPair 57 = freqLiteral057 := Root127CrossMultiplyRollout.freq057_pair

def freqLiteral058 : List (ℚ × ℚ) := [literal_t204, literal_t203]
theorem freq_eq058 : freqPair 58 = freqLiteral058 := Root127CrossMultiplyRollout.freq058_pair

def freqLiteral059 : List (ℚ × ℚ) := [literal_t202, literal_t201]
theorem freq_eq059 : freqPair 59 = freqLiteral059 := Root127CrossMultiplyRollout.freq059_pair

def freqLiteral060 : List (ℚ × ℚ) := [literal_t200, literal_t199]
theorem freq_eq060 : freqPair 60 = freqLiteral060 := Root127CrossMultiplyRollout.freq060_pair

def freqLiteral061 : List (ℚ × ℚ) := [literal_t198, literal_t197]
theorem freq_eq061 : freqPair 61 = freqLiteral061 := Root127CrossMultiplyRollout.freq061_pair

def freqLiteral062 : List (ℚ × ℚ) := [literal_t196, literal_t195]
theorem freq_eq062 : freqPair 62 = freqLiteral062 := Root127CrossMultiplyRollout.freq062_pair

def freqLiteral063 : List (ℚ × ℚ) := [literal_t194, literal_t193]
theorem freq_eq063 : freqPair 63 = freqLiteral063 := Root127CrossMultiplyRollout.freq063_pair

def freqLiteral064 : List (ℚ × ℚ) := [literal_t192, literal_t191]
theorem freq_eq064 : freqPair 64 = freqLiteral064 := Root127CrossMultiplyRollout.freq064_pair

def freqLiteral065 : List (ℚ × ℚ) := [literal_t190, literal_t189]
theorem freq_eq065 : freqPair 65 = freqLiteral065 := Root127CrossMultiplyRollout.freq065_pair

def freqLiteral066 : List (ℚ × ℚ) := [literal_t188, literal_t187]
theorem freq_eq066 : freqPair 66 = freqLiteral066 := Root127CrossMultiplyRollout.freq066_pair

def freqLiteral067 : List (ℚ × ℚ) := [literal_t186, literal_t185]
theorem freq_eq067 : freqPair 67 = freqLiteral067 := Root127CrossMultiplyRollout.freq067_pair

def freqLiteral068 : List (ℚ × ℚ) := [literal_t184, literal_t183]
theorem freq_eq068 : freqPair 68 = freqLiteral068 := Root127CrossMultiplyRollout.freq068_pair

def freqLiteral069 : List (ℚ × ℚ) := [literal_t182, literal_t181]
theorem freq_eq069 : freqPair 69 = freqLiteral069 := Root127CrossMultiplyRollout.freq069_pair

def freqLiteral070 : List (ℚ × ℚ) := [literal_t180, literal_t179]
theorem freq_eq070 : freqPair 70 = freqLiteral070 := Root127CrossMultiplyRollout.freq070_pair

def freqLiteral071 : List (ℚ × ℚ) := [literal_t178, literal_t177]
theorem freq_eq071 : freqPair 71 = freqLiteral071 := Root127CrossMultiplyRollout.freq071_pair

def freqLiteral072 : List (ℚ × ℚ) := [literal_t176, literal_t175]
theorem freq_eq072 : freqPair 72 = freqLiteral072 := Root127CrossMultiplyRollout.freq072_pair

def freqLiteral073 : List (ℚ × ℚ) := [literal_t174, literal_t173]
theorem freq_eq073 : freqPair 73 = freqLiteral073 := Root127CrossMultiplyRollout.freq073_pair

def freqLiteral074 : List (ℚ × ℚ) := [literal_t172, literal_t171]
theorem freq_eq074 : freqPair 74 = freqLiteral074 := Root127CrossMultiplyRollout.freq074_pair

def freqLiteral075 : List (ℚ × ℚ) := [literal_t170, literal_t169]
theorem freq_eq075 : freqPair 75 = freqLiteral075 := Root127CrossMultiplyRollout.freq075_pair

def freqLiteral076 : List (ℚ × ℚ) := [literal_t168, literal_t167]
theorem freq_eq076 : freqPair 76 = freqLiteral076 := Root127CrossMultiplyRollout.freq076_pair

def freqLiteral077 : List (ℚ × ℚ) := [literal_t166, literal_t165]
theorem freq_eq077 : freqPair 77 = freqLiteral077 := Root127CrossMultiplyRollout.freq077_pair

def freqLiteral078 : List (ℚ × ℚ) := [literal_t164, literal_t163]
theorem freq_eq078 : freqPair 78 = freqLiteral078 := Root127CrossMultiplyRollout.freq078_pair

def freqLiteral079 : List (ℚ × ℚ) := [literal_t162, literal_t161]
theorem freq_eq079 : freqPair 79 = freqLiteral079 := Root127CrossMultiplyRollout.freq079_pair

def freqLiteral080 : List (ℚ × ℚ) := [literal_t160, literal_t159]
theorem freq_eq080 : freqPair 80 = freqLiteral080 := Root127CrossMultiplyRollout.freq080_pair

def freqLiteral081 : List (ℚ × ℚ) := [literal_t158, literal_t157]
theorem freq_eq081 : freqPair 81 = freqLiteral081 := Root127CrossMultiplyRollout.freq081_pair

def freqLiteral082 : List (ℚ × ℚ) := [literal_t156, literal_t155]
theorem freq_eq082 : freqPair 82 = freqLiteral082 := Root127CrossMultiplyRollout.freq082_pair

def freqLiteral083 : List (ℚ × ℚ) := [literal_t154, literal_t153]
theorem freq_eq083 : freqPair 83 = freqLiteral083 := Root127CrossMultiplyRollout.freq083_pair

def freqLiteral084 : List (ℚ × ℚ) := [literal_t152, literal_t151]
theorem freq_eq084 : freqPair 84 = freqLiteral084 := Root127CrossMultiplyRollout.freq084_pair

def freqLiteral085 : List (ℚ × ℚ) := [literal_t150, literal_t149]
theorem freq_eq085 : freqPair 85 = freqLiteral085 := Root127CrossMultiplyRollout.freq085_pair

def freqLiteral086 : List (ℚ × ℚ) := [literal_t148, literal_t147]
theorem freq_eq086 : freqPair 86 = freqLiteral086 := Root127CrossMultiplyRollout.freq086_pair

def freqLiteral087 : List (ℚ × ℚ) := [literal_t146, literal_t145]
theorem freq_eq087 : freqPair 87 = freqLiteral087 := Root127CrossMultiplyRollout.freq087_pair

def freqLiteral088 : List (ℚ × ℚ) := [literal_t144, literal_t143]
theorem freq_eq088 : freqPair 88 = freqLiteral088 := Root127CrossMultiplyRollout.freq088_pair

def freqLiteral089 : List (ℚ × ℚ) := [literal_t142, literal_t141]
theorem freq_eq089 : freqPair 89 = freqLiteral089 := Root127CrossMultiplyRollout.freq089_pair

def freqLiteral090 : List (ℚ × ℚ) := [literal_t140, literal_t139]
theorem freq_eq090 : freqPair 90 = freqLiteral090 := Root127CrossMultiplyRollout.freq090_pair

def freqLiteral091 : List (ℚ × ℚ) := [literal_t138, literal_t137]
theorem freq_eq091 : freqPair 91 = freqLiteral091 := Root127CrossMultiplyRollout.freq091_pair

def freqLiteral092 : List (ℚ × ℚ) := [literal_t136, literal_t135]
theorem freq_eq092 : freqPair 92 = freqLiteral092 := Root127CrossMultiplyRollout.freq092_pair

def freqLiteral093 : List (ℚ × ℚ) := [literal_t134, literal_t133]
theorem freq_eq093 : freqPair 93 = freqLiteral093 := Root127CrossMultiplyRollout.freq093_pair

def freqLiteral094 : List (ℚ × ℚ) := [literal_t132, literal_t131]
theorem freq_eq094 : freqPair 94 = freqLiteral094 := Root127CrossMultiplyRollout.freq094_pair

def freqLiteral095 : List (ℚ × ℚ) := [literal_t130, literal_t129]
theorem freq_eq095 : freqPair 95 = freqLiteral095 := Root127CrossMultiplyRollout.freq095_pair

def freqLiteral096 : List (ℚ × ℚ) := [literal_t128, literal_t127]
theorem freq_eq096 : freqPair 96 = freqLiteral096 := Root127CrossMultiplyRollout.freq096_pair

def freqLiteral097 : List (ℚ × ℚ) := [literal_t126, literal_t125]
theorem freq_eq097 : freqPair 97 = freqLiteral097 := Root127CrossMultiplyRollout.freq097_pair

def freqLiteral098 : List (ℚ × ℚ) := [literal_t124, literal_t123]
theorem freq_eq098 : freqPair 98 = freqLiteral098 := Root127CrossMultiplyRollout.freq098_pair

def freqLiteral099 : List (ℚ × ℚ) := [literal_t122, literal_t121]
theorem freq_eq099 : freqPair 99 = freqLiteral099 := Root127CrossMultiplyRollout.freq099_pair

def freqLiteral100 : List (ℚ × ℚ) := [literal_t120, literal_t119]
theorem freq_eq100 : freqPair 100 = freqLiteral100 := Root127CrossMultiplyRollout.freq100_pair

def freqLiteral101 : List (ℚ × ℚ) := [literal_t118, literal_t117]
theorem freq_eq101 : freqPair 101 = freqLiteral101 := Root127CrossMultiplyRollout.freq101_pair

def freqLiteral102 : List (ℚ × ℚ) := [literal_t116, literal_t115]
theorem freq_eq102 : freqPair 102 = freqLiteral102 := Root127CrossMultiplyRollout.freq102_pair

def freqLiteral103 : List (ℚ × ℚ) := [literal_t114, literal_t113]
theorem freq_eq103 : freqPair 103 = freqLiteral103 := Root127CrossMultiplyRollout.freq103_pair

def freqLiteral104 : List (ℚ × ℚ) := [literal_t112, literal_t111]
theorem freq_eq104 : freqPair 104 = freqLiteral104 := Root127CrossMultiplyRollout.freq104_pair

def freqLiteral105 : List (ℚ × ℚ) := [literal_t110, literal_t109]
theorem freq_eq105 : freqPair 105 = freqLiteral105 := Root127CrossMultiplyRollout.freq105_pair

def freqLiteral106 : List (ℚ × ℚ) := [literal_t108, literal_t107]
theorem freq_eq106 : freqPair 106 = freqLiteral106 := Root127CrossMultiplyRollout.freq106_pair

def freqLiteral107 : List (ℚ × ℚ) := [literal_t106, literal_t105]
theorem freq_eq107 : freqPair 107 = freqLiteral107 := Root127CrossMultiplyRollout.freq107_pair

def freqLiteral108 : List (ℚ × ℚ) := [literal_t104, literal_t103]
theorem freq_eq108 : freqPair 108 = freqLiteral108 := Root127CrossMultiplyRollout.freq108_pair

def freqLiteral109 : List (ℚ × ℚ) := [literal_t102, literal_t101]
theorem freq_eq109 : freqPair 109 = freqLiteral109 := Root127CrossMultiplyRollout.freq109_pair

def freqLiteral110 : List (ℚ × ℚ) := [literal_t100, literal_t099]
theorem freq_eq110 : freqPair 110 = freqLiteral110 := Root127CrossMultiplyRollout.freq110_pair

def freqLiteral111 : List (ℚ × ℚ) := [literal_t098, literal_t097]
theorem freq_eq111 : freqPair 111 = freqLiteral111 := Root127CrossMultiplyRollout.freq111_pair

def freqLiteral112 : List (ℚ × ℚ) := [literal_t096, literal_t095]
theorem freq_eq112 : freqPair 112 = freqLiteral112 := Root127CrossMultiplyRollout.freq112_pair

def freqLiteral113 : List (ℚ × ℚ) := [literal_t094, literal_t093]
theorem freq_eq113 : freqPair 113 = freqLiteral113 := Root127CrossMultiplyRollout.freq113_pair

def freqLiteral114 : List (ℚ × ℚ) := [literal_t092, literal_t091]
theorem freq_eq114 : freqPair 114 = freqLiteral114 := Root127CrossMultiplyRollout.freq114_pair

def freqLiteral115 : List (ℚ × ℚ) := [literal_t090, literal_t089]
theorem freq_eq115 : freqPair 115 = freqLiteral115 := Root127CrossMultiplyRollout.freq115_pair

def freqLiteral116 : List (ℚ × ℚ) := [literal_t088, literal_t087]
theorem freq_eq116 : freqPair 116 = freqLiteral116 := Root127CrossMultiplyRollout.freq116_pair

def freqLiteral117 : List (ℚ × ℚ) := [literal_t086, literal_t085]
theorem freq_eq117 : freqPair 117 = freqLiteral117 := Root127CrossMultiplyRollout.freq117_pair

def freqLiteral118 : List (ℚ × ℚ) := [literal_t084, literal_t083]
theorem freq_eq118 : freqPair 118 = freqLiteral118 := Root127CrossMultiplyRollout.freq118_pair

def freqLiteral119 : List (ℚ × ℚ) := [literal_t082, literal_t081]
theorem freq_eq119 : freqPair 119 = freqLiteral119 := Root127CrossMultiplyRollout.freq119_pair

def freqLiteral120 : List (ℚ × ℚ) := [literal_t080, literal_t079]
theorem freq_eq120 : freqPair 120 = freqLiteral120 := Root127CrossMultiplyRollout.freq120_pair

def freqLiteral121 : List (ℚ × ℚ) := [literal_t078, literal_t077]
theorem freq_eq121 : freqPair 121 = freqLiteral121 := Root127CrossMultiplyRollout.freq121_pair

def freqLiteral122 : List (ℚ × ℚ) := [literal_t076, literal_t075]
theorem freq_eq122 : freqPair 122 = freqLiteral122 := Root127CrossMultiplyRollout.freq122_pair

def freqLiteral123 : List (ℚ × ℚ) := [literal_t074, literal_t073]
theorem freq_eq123 : freqPair 123 = freqLiteral123 := Root127CrossMultiplyRollout.freq123_pair

def freqLiteral124 : List (ℚ × ℚ) := [literal_t072, literal_t071]
theorem freq_eq124 : freqPair 124 = freqLiteral124 := Root127CrossMultiplyRollout.freq124_pair

def freqLiteral125 : List (ℚ × ℚ) := [literal_t070, literal_t069]
theorem freq_eq125 : freqPair 125 = freqLiteral125 := Root127CrossMultiplyRollout.freq125_pair

def freqLiteral126 : List (ℚ × ℚ) := [literal_t068, literal_t067]
theorem freq_eq126 : freqPair 126 = freqLiteral126 := Root127CrossMultiplyRollout.freq126_pair

def freqLiteral127 : List (ℚ × ℚ) := [literal_t066, literal_t065]
theorem freq_eq127 : freqPair 127 = freqLiteral127 := Root127CrossMultiplyRollout.freq127_pair

def freqLiteral128 : List (ℚ × ℚ) := [literal_t064, literal_t063]
theorem freq_eq128 : freqPair 128 = freqLiteral128 := Root127CrossMultiplyRollout.freq128_pair

def freqLiteral129 : List (ℚ × ℚ) := [literal_t062, literal_t061]
theorem freq_eq129 : freqPair 129 = freqLiteral129 := Root127CrossMultiplyRollout.freq129_pair

def freqLiteral130 : List (ℚ × ℚ) := [literal_t060, literal_t059]
theorem freq_eq130 : freqPair 130 = freqLiteral130 := Root127CrossMultiplyRollout.freq130_pair

def freqLiteral131 : List (ℚ × ℚ) := [literal_t058, literal_t057]
theorem freq_eq131 : freqPair 131 = freqLiteral131 := Root127CrossMultiplyRollout.freq131_pair

def freqLiteral132 : List (ℚ × ℚ) := [literal_t056, literal_t055]
theorem freq_eq132 : freqPair 132 = freqLiteral132 := Root127CrossMultiplyRollout.freq132_pair

def freqLiteral133 : List (ℚ × ℚ) := [literal_t054, literal_t053]
theorem freq_eq133 : freqPair 133 = freqLiteral133 := Root127CrossMultiplyRollout.freq133_pair

def freqLiteral134 : List (ℚ × ℚ) := [literal_t052, literal_t051]
theorem freq_eq134 : freqPair 134 = freqLiteral134 := Root127CrossMultiplyRollout.freq134_pair

def freqLiteral135 : List (ℚ × ℚ) := [literal_t050, literal_t049]
theorem freq_eq135 : freqPair 135 = freqLiteral135 := Root127CrossMultiplyRollout.freq135_pair

def freqLiteral136 : List (ℚ × ℚ) := [literal_t048, literal_t047]
theorem freq_eq136 : freqPair 136 = freqLiteral136 := Root127CrossMultiplyRollout.freq136_pair

def freqLiteral137 : List (ℚ × ℚ) := [literal_t046, literal_t045]
theorem freq_eq137 : freqPair 137 = freqLiteral137 := Root127CrossMultiplyRollout.freq137_pair

def freqLiteral138 : List (ℚ × ℚ) := [literal_t044, literal_t043]
theorem freq_eq138 : freqPair 138 = freqLiteral138 := Root127CrossMultiplyRollout.freq138_pair

def freqLiteral139 : List (ℚ × ℚ) := [literal_t042, literal_t041]
theorem freq_eq139 : freqPair 139 = freqLiteral139 := Root127CrossMultiplyRollout.freq139_pair

def freqLiteral140 : List (ℚ × ℚ) := [literal_t040, literal_t039]
theorem freq_eq140 : freqPair 140 = freqLiteral140 := Root127CrossMultiplyRollout.freq140_pair

def freqLiteral141 : List (ℚ × ℚ) := [literal_t038, literal_t037]
theorem freq_eq141 : freqPair 141 = freqLiteral141 := Root127CrossMultiplyRollout.freq141_pair

def freqLiteral142 : List (ℚ × ℚ) := [literal_t036, literal_t035]
theorem freq_eq142 : freqPair 142 = freqLiteral142 := Root127CrossMultiplyRollout.freq142_pair

def freqLiteral143 : List (ℚ × ℚ) := [literal_t034, literal_t033]
theorem freq_eq143 : freqPair 143 = freqLiteral143 := Root127CrossMultiplyRollout.freq143_pair

def freqLiteral144 : List (ℚ × ℚ) := [literal_t032, literal_t031]
theorem freq_eq144 : freqPair 144 = freqLiteral144 := Root127CrossMultiplyRollout.freq144_pair

def freqLiteral145 : List (ℚ × ℚ) := [literal_t030, literal_t029]
theorem freq_eq145 : freqPair 145 = freqLiteral145 := Root127CrossMultiplyRollout.freq145_pair

def freqLiteral146 : List (ℚ × ℚ) := [literal_t028, literal_t027]
theorem freq_eq146 : freqPair 146 = freqLiteral146 := Root127CrossMultiplyRollout.freq146_pair

def freqLiteral147 : List (ℚ × ℚ) := [literal_t026, literal_t025]
theorem freq_eq147 : freqPair 147 = freqLiteral147 := Root127CrossMultiplyRollout.freq147_pair

def freqLiteral148 : List (ℚ × ℚ) := [literal_t024, literal_t023]
theorem freq_eq148 : freqPair 148 = freqLiteral148 := Root127CrossMultiplyRollout.freq148_pair

def freqLiteral149 : List (ℚ × ℚ) := [literal_t022, literal_t021]
theorem freq_eq149 : freqPair 149 = freqLiteral149 := Root127CrossMultiplyRollout.freq149_pair

def freqLiteral150 : List (ℚ × ℚ) := [literal_t020, literal_t019]
theorem freq_eq150 : freqPair 150 = freqLiteral150 := Root127CrossMultiplyRollout.freq150_pair

def freqLiteral151 : List (ℚ × ℚ) := [literal_t018, literal_t017]
theorem freq_eq151 : freqPair 151 = freqLiteral151 := Root127CrossMultiplyRollout.freq151_pair

def freqLiteral152 : List (ℚ × ℚ) := [literal_t016, literal_t015]
theorem freq_eq152 : freqPair 152 = freqLiteral152 := Root127CrossMultiplyRollout.freq152_pair

def freqLiteral153 : List (ℚ × ℚ) := [literal_t014, literal_t013]
theorem freq_eq153 : freqPair 153 = freqLiteral153 := Root127CrossMultiplyRollout.freq153_pair

def freqLiteral154 : List (ℚ × ℚ) := [literal_t012, literal_t011]
theorem freq_eq154 : freqPair 154 = freqLiteral154 := Root127CrossMultiplyRollout.freq154_pair

def freqLiteral155 : List (ℚ × ℚ) := [literal_t010, literal_t009]
theorem freq_eq155 : freqPair 155 = freqLiteral155 := Root127CrossMultiplyRollout.freq155_pair

def freqLiteral156 : List (ℚ × ℚ) := [literal_t008, literal_t007]
theorem freq_eq156 : freqPair 156 = freqLiteral156 := Root127CrossMultiplyRollout.freq156_pair

def freqLiteral157 : List (ℚ × ℚ) := [literal_t006, literal_t005]
theorem freq_eq157 : freqPair 157 = freqLiteral157 := Root127CrossMultiplyRollout.freq157_pair

def freqLiteral158 : List (ℚ × ℚ) := [literal_t004, literal_t003]
theorem freq_eq158 : freqPair 158 = freqLiteral158 := Root127CrossMultiplyRollout.freq158_pair

def freqLiteral159 : List (ℚ × ℚ) := [literal_t002, literal_t001]
theorem freq_eq159 : freqPair 159 = freqLiteral159 := Root127CrossMultiplyRollout.freq159_pair

def freqBlock000 {α : Type*} (f : ℕ → List α) : List α :=
  (f 0 ++ (f 1 ++ (f 2 ++ (f 3 ++ (f 4 ++ (f 5 ++ (f 6 ++ (f 7 ++ []))))))))
def freqLiteralBlock000 : List (ℚ × ℚ) :=
  (freqLiteral000 ++ (freqLiteral001 ++ (freqLiteral002 ++ (freqLiteral003 ++ (freqLiteral004 ++ (freqLiteral005 ++ (freqLiteral006 ++ (freqLiteral007 ++ []))))))))
theorem freq_block_eq000 : freqBlock000 freqPair = freqLiteralBlock000 := by
  exact (congrArg₂ List.append freq_eq000 (congrArg₂ List.append freq_eq001 (congrArg₂ List.append freq_eq002 (congrArg₂ List.append freq_eq003 (congrArg₂ List.append freq_eq004 (congrArg₂ List.append freq_eq005 (congrArg₂ List.append freq_eq006 (congrArg₂ List.append freq_eq007 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock001 {α : Type*} (f : ℕ → List α) : List α :=
  (f 8 ++ (f 9 ++ (f 10 ++ (f 11 ++ (f 12 ++ (f 13 ++ (f 14 ++ (f 15 ++ []))))))))
def freqLiteralBlock001 : List (ℚ × ℚ) :=
  (freqLiteral008 ++ (freqLiteral009 ++ (freqLiteral010 ++ (freqLiteral011 ++ (freqLiteral012 ++ (freqLiteral013 ++ (freqLiteral014 ++ (freqLiteral015 ++ []))))))))
theorem freq_block_eq001 : freqBlock001 freqPair = freqLiteralBlock001 := by
  exact (congrArg₂ List.append freq_eq008 (congrArg₂ List.append freq_eq009 (congrArg₂ List.append freq_eq010 (congrArg₂ List.append freq_eq011 (congrArg₂ List.append freq_eq012 (congrArg₂ List.append freq_eq013 (congrArg₂ List.append freq_eq014 (congrArg₂ List.append freq_eq015 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock002 {α : Type*} (f : ℕ → List α) : List α :=
  (f 16 ++ (f 17 ++ (f 18 ++ (f 19 ++ (f 20 ++ (f 21 ++ (f 22 ++ (f 23 ++ []))))))))
def freqLiteralBlock002 : List (ℚ × ℚ) :=
  (freqLiteral016 ++ (freqLiteral017 ++ (freqLiteral018 ++ (freqLiteral019 ++ (freqLiteral020 ++ (freqLiteral021 ++ (freqLiteral022 ++ (freqLiteral023 ++ []))))))))
theorem freq_block_eq002 : freqBlock002 freqPair = freqLiteralBlock002 := by
  exact (congrArg₂ List.append freq_eq016 (congrArg₂ List.append freq_eq017 (congrArg₂ List.append freq_eq018 (congrArg₂ List.append freq_eq019 (congrArg₂ List.append freq_eq020 (congrArg₂ List.append freq_eq021 (congrArg₂ List.append freq_eq022 (congrArg₂ List.append freq_eq023 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock003 {α : Type*} (f : ℕ → List α) : List α :=
  (f 24 ++ (f 25 ++ (f 26 ++ (f 27 ++ (f 28 ++ (f 29 ++ (f 30 ++ (f 31 ++ []))))))))
def freqLiteralBlock003 : List (ℚ × ℚ) :=
  (freqLiteral024 ++ (freqLiteral025 ++ (freqLiteral026 ++ (freqLiteral027 ++ (freqLiteral028 ++ (freqLiteral029 ++ (freqLiteral030 ++ (freqLiteral031 ++ []))))))))
theorem freq_block_eq003 : freqBlock003 freqPair = freqLiteralBlock003 := by
  exact (congrArg₂ List.append freq_eq024 (congrArg₂ List.append freq_eq025 (congrArg₂ List.append freq_eq026 (congrArg₂ List.append freq_eq027 (congrArg₂ List.append freq_eq028 (congrArg₂ List.append freq_eq029 (congrArg₂ List.append freq_eq030 (congrArg₂ List.append freq_eq031 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock004 {α : Type*} (f : ℕ → List α) : List α :=
  (f 32 ++ (f 33 ++ (f 34 ++ (f 35 ++ (f 36 ++ (f 37 ++ (f 38 ++ (f 39 ++ []))))))))
def freqLiteralBlock004 : List (ℚ × ℚ) :=
  (freqLiteral032 ++ (freqLiteral033 ++ (freqLiteral034 ++ (freqLiteral035 ++ (freqLiteral036 ++ (freqLiteral037 ++ (freqLiteral038 ++ (freqLiteral039 ++ []))))))))
theorem freq_block_eq004 : freqBlock004 freqPair = freqLiteralBlock004 := by
  exact (congrArg₂ List.append freq_eq032 (congrArg₂ List.append freq_eq033 (congrArg₂ List.append freq_eq034 (congrArg₂ List.append freq_eq035 (congrArg₂ List.append freq_eq036 (congrArg₂ List.append freq_eq037 (congrArg₂ List.append freq_eq038 (congrArg₂ List.append freq_eq039 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock005 {α : Type*} (f : ℕ → List α) : List α :=
  (f 40 ++ (f 41 ++ (f 42 ++ (f 43 ++ (f 44 ++ (f 45 ++ (f 46 ++ (f 47 ++ []))))))))
def freqLiteralBlock005 : List (ℚ × ℚ) :=
  (freqLiteral040 ++ (freqLiteral041 ++ (freqLiteral042 ++ (freqLiteral043 ++ (freqLiteral044 ++ (freqLiteral045 ++ (freqLiteral046 ++ (freqLiteral047 ++ []))))))))
theorem freq_block_eq005 : freqBlock005 freqPair = freqLiteralBlock005 := by
  exact (congrArg₂ List.append freq_eq040 (congrArg₂ List.append freq_eq041 (congrArg₂ List.append freq_eq042 (congrArg₂ List.append freq_eq043 (congrArg₂ List.append freq_eq044 (congrArg₂ List.append freq_eq045 (congrArg₂ List.append freq_eq046 (congrArg₂ List.append freq_eq047 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock006 {α : Type*} (f : ℕ → List α) : List α :=
  (f 48 ++ (f 49 ++ (f 50 ++ (f 51 ++ (f 52 ++ (f 53 ++ (f 54 ++ (f 55 ++ []))))))))
def freqLiteralBlock006 : List (ℚ × ℚ) :=
  (freqLiteral048 ++ (freqLiteral049 ++ (freqLiteral050 ++ (freqLiteral051 ++ (freqLiteral052 ++ (freqLiteral053 ++ (freqLiteral054 ++ (freqLiteral055 ++ []))))))))
theorem freq_block_eq006 : freqBlock006 freqPair = freqLiteralBlock006 := by
  exact (congrArg₂ List.append freq_eq048 (congrArg₂ List.append freq_eq049 (congrArg₂ List.append freq_eq050 (congrArg₂ List.append freq_eq051 (congrArg₂ List.append freq_eq052 (congrArg₂ List.append freq_eq053 (congrArg₂ List.append freq_eq054 (congrArg₂ List.append freq_eq055 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock007 {α : Type*} (f : ℕ → List α) : List α :=
  (f 56 ++ (f 57 ++ (f 58 ++ (f 59 ++ (f 60 ++ (f 61 ++ (f 62 ++ (f 63 ++ []))))))))
def freqLiteralBlock007 : List (ℚ × ℚ) :=
  (freqLiteral056 ++ (freqLiteral057 ++ (freqLiteral058 ++ (freqLiteral059 ++ (freqLiteral060 ++ (freqLiteral061 ++ (freqLiteral062 ++ (freqLiteral063 ++ []))))))))
theorem freq_block_eq007 : freqBlock007 freqPair = freqLiteralBlock007 := by
  exact (congrArg₂ List.append freq_eq056 (congrArg₂ List.append freq_eq057 (congrArg₂ List.append freq_eq058 (congrArg₂ List.append freq_eq059 (congrArg₂ List.append freq_eq060 (congrArg₂ List.append freq_eq061 (congrArg₂ List.append freq_eq062 (congrArg₂ List.append freq_eq063 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock008 {α : Type*} (f : ℕ → List α) : List α :=
  (f 64 ++ (f 65 ++ (f 66 ++ (f 67 ++ (f 68 ++ (f 69 ++ (f 70 ++ (f 71 ++ []))))))))
def freqLiteralBlock008 : List (ℚ × ℚ) :=
  (freqLiteral064 ++ (freqLiteral065 ++ (freqLiteral066 ++ (freqLiteral067 ++ (freqLiteral068 ++ (freqLiteral069 ++ (freqLiteral070 ++ (freqLiteral071 ++ []))))))))
theorem freq_block_eq008 : freqBlock008 freqPair = freqLiteralBlock008 := by
  exact (congrArg₂ List.append freq_eq064 (congrArg₂ List.append freq_eq065 (congrArg₂ List.append freq_eq066 (congrArg₂ List.append freq_eq067 (congrArg₂ List.append freq_eq068 (congrArg₂ List.append freq_eq069 (congrArg₂ List.append freq_eq070 (congrArg₂ List.append freq_eq071 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock009 {α : Type*} (f : ℕ → List α) : List α :=
  (f 72 ++ (f 73 ++ (f 74 ++ (f 75 ++ (f 76 ++ (f 77 ++ (f 78 ++ (f 79 ++ []))))))))
def freqLiteralBlock009 : List (ℚ × ℚ) :=
  (freqLiteral072 ++ (freqLiteral073 ++ (freqLiteral074 ++ (freqLiteral075 ++ (freqLiteral076 ++ (freqLiteral077 ++ (freqLiteral078 ++ (freqLiteral079 ++ []))))))))
theorem freq_block_eq009 : freqBlock009 freqPair = freqLiteralBlock009 := by
  exact (congrArg₂ List.append freq_eq072 (congrArg₂ List.append freq_eq073 (congrArg₂ List.append freq_eq074 (congrArg₂ List.append freq_eq075 (congrArg₂ List.append freq_eq076 (congrArg₂ List.append freq_eq077 (congrArg₂ List.append freq_eq078 (congrArg₂ List.append freq_eq079 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock010 {α : Type*} (f : ℕ → List α) : List α :=
  (f 80 ++ (f 81 ++ (f 82 ++ (f 83 ++ (f 84 ++ (f 85 ++ (f 86 ++ (f 87 ++ []))))))))
def freqLiteralBlock010 : List (ℚ × ℚ) :=
  (freqLiteral080 ++ (freqLiteral081 ++ (freqLiteral082 ++ (freqLiteral083 ++ (freqLiteral084 ++ (freqLiteral085 ++ (freqLiteral086 ++ (freqLiteral087 ++ []))))))))
theorem freq_block_eq010 : freqBlock010 freqPair = freqLiteralBlock010 := by
  exact (congrArg₂ List.append freq_eq080 (congrArg₂ List.append freq_eq081 (congrArg₂ List.append freq_eq082 (congrArg₂ List.append freq_eq083 (congrArg₂ List.append freq_eq084 (congrArg₂ List.append freq_eq085 (congrArg₂ List.append freq_eq086 (congrArg₂ List.append freq_eq087 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock011 {α : Type*} (f : ℕ → List α) : List α :=
  (f 88 ++ (f 89 ++ (f 90 ++ (f 91 ++ (f 92 ++ (f 93 ++ (f 94 ++ (f 95 ++ []))))))))
def freqLiteralBlock011 : List (ℚ × ℚ) :=
  (freqLiteral088 ++ (freqLiteral089 ++ (freqLiteral090 ++ (freqLiteral091 ++ (freqLiteral092 ++ (freqLiteral093 ++ (freqLiteral094 ++ (freqLiteral095 ++ []))))))))
theorem freq_block_eq011 : freqBlock011 freqPair = freqLiteralBlock011 := by
  exact (congrArg₂ List.append freq_eq088 (congrArg₂ List.append freq_eq089 (congrArg₂ List.append freq_eq090 (congrArg₂ List.append freq_eq091 (congrArg₂ List.append freq_eq092 (congrArg₂ List.append freq_eq093 (congrArg₂ List.append freq_eq094 (congrArg₂ List.append freq_eq095 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock012 {α : Type*} (f : ℕ → List α) : List α :=
  (f 96 ++ (f 97 ++ (f 98 ++ (f 99 ++ (f 100 ++ (f 101 ++ (f 102 ++ (f 103 ++ []))))))))
def freqLiteralBlock012 : List (ℚ × ℚ) :=
  (freqLiteral096 ++ (freqLiteral097 ++ (freqLiteral098 ++ (freqLiteral099 ++ (freqLiteral100 ++ (freqLiteral101 ++ (freqLiteral102 ++ (freqLiteral103 ++ []))))))))
theorem freq_block_eq012 : freqBlock012 freqPair = freqLiteralBlock012 := by
  exact (congrArg₂ List.append freq_eq096 (congrArg₂ List.append freq_eq097 (congrArg₂ List.append freq_eq098 (congrArg₂ List.append freq_eq099 (congrArg₂ List.append freq_eq100 (congrArg₂ List.append freq_eq101 (congrArg₂ List.append freq_eq102 (congrArg₂ List.append freq_eq103 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock013 {α : Type*} (f : ℕ → List α) : List α :=
  (f 104 ++ (f 105 ++ (f 106 ++ (f 107 ++ (f 108 ++ (f 109 ++ (f 110 ++ (f 111 ++ []))))))))
def freqLiteralBlock013 : List (ℚ × ℚ) :=
  (freqLiteral104 ++ (freqLiteral105 ++ (freqLiteral106 ++ (freqLiteral107 ++ (freqLiteral108 ++ (freqLiteral109 ++ (freqLiteral110 ++ (freqLiteral111 ++ []))))))))
theorem freq_block_eq013 : freqBlock013 freqPair = freqLiteralBlock013 := by
  exact (congrArg₂ List.append freq_eq104 (congrArg₂ List.append freq_eq105 (congrArg₂ List.append freq_eq106 (congrArg₂ List.append freq_eq107 (congrArg₂ List.append freq_eq108 (congrArg₂ List.append freq_eq109 (congrArg₂ List.append freq_eq110 (congrArg₂ List.append freq_eq111 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock014 {α : Type*} (f : ℕ → List α) : List α :=
  (f 112 ++ (f 113 ++ (f 114 ++ (f 115 ++ (f 116 ++ (f 117 ++ (f 118 ++ (f 119 ++ []))))))))
def freqLiteralBlock014 : List (ℚ × ℚ) :=
  (freqLiteral112 ++ (freqLiteral113 ++ (freqLiteral114 ++ (freqLiteral115 ++ (freqLiteral116 ++ (freqLiteral117 ++ (freqLiteral118 ++ (freqLiteral119 ++ []))))))))
theorem freq_block_eq014 : freqBlock014 freqPair = freqLiteralBlock014 := by
  exact (congrArg₂ List.append freq_eq112 (congrArg₂ List.append freq_eq113 (congrArg₂ List.append freq_eq114 (congrArg₂ List.append freq_eq115 (congrArg₂ List.append freq_eq116 (congrArg₂ List.append freq_eq117 (congrArg₂ List.append freq_eq118 (congrArg₂ List.append freq_eq119 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock015 {α : Type*} (f : ℕ → List α) : List α :=
  (f 120 ++ (f 121 ++ (f 122 ++ (f 123 ++ (f 124 ++ (f 125 ++ (f 126 ++ (f 127 ++ []))))))))
def freqLiteralBlock015 : List (ℚ × ℚ) :=
  (freqLiteral120 ++ (freqLiteral121 ++ (freqLiteral122 ++ (freqLiteral123 ++ (freqLiteral124 ++ (freqLiteral125 ++ (freqLiteral126 ++ (freqLiteral127 ++ []))))))))
theorem freq_block_eq015 : freqBlock015 freqPair = freqLiteralBlock015 := by
  exact (congrArg₂ List.append freq_eq120 (congrArg₂ List.append freq_eq121 (congrArg₂ List.append freq_eq122 (congrArg₂ List.append freq_eq123 (congrArg₂ List.append freq_eq124 (congrArg₂ List.append freq_eq125 (congrArg₂ List.append freq_eq126 (congrArg₂ List.append freq_eq127 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock016 {α : Type*} (f : ℕ → List α) : List α :=
  (f 128 ++ (f 129 ++ (f 130 ++ (f 131 ++ (f 132 ++ (f 133 ++ (f 134 ++ (f 135 ++ []))))))))
def freqLiteralBlock016 : List (ℚ × ℚ) :=
  (freqLiteral128 ++ (freqLiteral129 ++ (freqLiteral130 ++ (freqLiteral131 ++ (freqLiteral132 ++ (freqLiteral133 ++ (freqLiteral134 ++ (freqLiteral135 ++ []))))))))
theorem freq_block_eq016 : freqBlock016 freqPair = freqLiteralBlock016 := by
  exact (congrArg₂ List.append freq_eq128 (congrArg₂ List.append freq_eq129 (congrArg₂ List.append freq_eq130 (congrArg₂ List.append freq_eq131 (congrArg₂ List.append freq_eq132 (congrArg₂ List.append freq_eq133 (congrArg₂ List.append freq_eq134 (congrArg₂ List.append freq_eq135 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock017 {α : Type*} (f : ℕ → List α) : List α :=
  (f 136 ++ (f 137 ++ (f 138 ++ (f 139 ++ (f 140 ++ (f 141 ++ (f 142 ++ (f 143 ++ []))))))))
def freqLiteralBlock017 : List (ℚ × ℚ) :=
  (freqLiteral136 ++ (freqLiteral137 ++ (freqLiteral138 ++ (freqLiteral139 ++ (freqLiteral140 ++ (freqLiteral141 ++ (freqLiteral142 ++ (freqLiteral143 ++ []))))))))
theorem freq_block_eq017 : freqBlock017 freqPair = freqLiteralBlock017 := by
  exact (congrArg₂ List.append freq_eq136 (congrArg₂ List.append freq_eq137 (congrArg₂ List.append freq_eq138 (congrArg₂ List.append freq_eq139 (congrArg₂ List.append freq_eq140 (congrArg₂ List.append freq_eq141 (congrArg₂ List.append freq_eq142 (congrArg₂ List.append freq_eq143 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock018 {α : Type*} (f : ℕ → List α) : List α :=
  (f 144 ++ (f 145 ++ (f 146 ++ (f 147 ++ (f 148 ++ (f 149 ++ (f 150 ++ (f 151 ++ []))))))))
def freqLiteralBlock018 : List (ℚ × ℚ) :=
  (freqLiteral144 ++ (freqLiteral145 ++ (freqLiteral146 ++ (freqLiteral147 ++ (freqLiteral148 ++ (freqLiteral149 ++ (freqLiteral150 ++ (freqLiteral151 ++ []))))))))
theorem freq_block_eq018 : freqBlock018 freqPair = freqLiteralBlock018 := by
  exact (congrArg₂ List.append freq_eq144 (congrArg₂ List.append freq_eq145 (congrArg₂ List.append freq_eq146 (congrArg₂ List.append freq_eq147 (congrArg₂ List.append freq_eq148 (congrArg₂ List.append freq_eq149 (congrArg₂ List.append freq_eq150 (congrArg₂ List.append freq_eq151 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

def freqBlock019 {α : Type*} (f : ℕ → List α) : List α :=
  (f 152 ++ (f 153 ++ (f 154 ++ (f 155 ++ (f 156 ++ (f 157 ++ (f 158 ++ (f 159 ++ []))))))))
def freqLiteralBlock019 : List (ℚ × ℚ) :=
  (freqLiteral152 ++ (freqLiteral153 ++ (freqLiteral154 ++ (freqLiteral155 ++ (freqLiteral156 ++ (freqLiteral157 ++ (freqLiteral158 ++ (freqLiteral159 ++ []))))))))
theorem freq_block_eq019 : freqBlock019 freqPair = freqLiteralBlock019 := by
  exact (congrArg₂ List.append freq_eq152 (congrArg₂ List.append freq_eq153 (congrArg₂ List.append freq_eq154 (congrArg₂ List.append freq_eq155 (congrArg₂ List.append freq_eq156 (congrArg₂ List.append freq_eq157 (congrArg₂ List.append freq_eq158 (congrArg₂ List.append freq_eq159 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))

theorem freq_range_step000 {α : Type*} (f : ℕ → List α) :
    (List.range 8).flatMap f = (List.range 0).flatMap f ++ freqBlock000 f :=
  range_add8 f 0

theorem freq_range_prefix000 {α : Type*} (f : ℕ → List α) :
    (List.range 8).flatMap f = (freqBlock000 f ++ []) := by
  simpa only [List.range_zero, List.flatMap_nil, List.nil_append, List.append_nil] using freq_range_step000 f

theorem freq_range_step001 {α : Type*} (f : ℕ → List α) :
    (List.range 16).flatMap f = (List.range 8).flatMap f ++ freqBlock001 f :=
  range_add8 f 8

theorem freq_range_prefix001 {α : Type*} (f : ℕ → List α) :
    (List.range 16).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ [])) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step001 f).trans
      (congrArg (fun xs => xs ++ freqBlock001 f) (freq_range_prefix000 f)))

theorem freq_range_step002 {α : Type*} (f : ℕ → List α) :
    (List.range 24).flatMap f = (List.range 16).flatMap f ++ freqBlock002 f :=
  range_add8 f 16

theorem freq_range_prefix002 {α : Type*} (f : ℕ → List α) :
    (List.range 24).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ []))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step002 f).trans
      (congrArg (fun xs => xs ++ freqBlock002 f) (freq_range_prefix001 f)))

theorem freq_range_step003 {α : Type*} (f : ℕ → List α) :
    (List.range 32).flatMap f = (List.range 24).flatMap f ++ freqBlock003 f :=
  range_add8 f 24

theorem freq_range_prefix003 {α : Type*} (f : ℕ → List α) :
    (List.range 32).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ [])))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step003 f).trans
      (congrArg (fun xs => xs ++ freqBlock003 f) (freq_range_prefix002 f)))

theorem freq_range_step004 {α : Type*} (f : ℕ → List α) :
    (List.range 40).flatMap f = (List.range 32).flatMap f ++ freqBlock004 f :=
  range_add8 f 32

theorem freq_range_prefix004 {α : Type*} (f : ℕ → List α) :
    (List.range 40).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ []))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step004 f).trans
      (congrArg (fun xs => xs ++ freqBlock004 f) (freq_range_prefix003 f)))

theorem freq_range_step005 {α : Type*} (f : ℕ → List α) :
    (List.range 48).flatMap f = (List.range 40).flatMap f ++ freqBlock005 f :=
  range_add8 f 40

theorem freq_range_prefix005 {α : Type*} (f : ℕ → List α) :
    (List.range 48).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ [])))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step005 f).trans
      (congrArg (fun xs => xs ++ freqBlock005 f) (freq_range_prefix004 f)))

theorem freq_range_step006 {α : Type*} (f : ℕ → List α) :
    (List.range 56).flatMap f = (List.range 48).flatMap f ++ freqBlock006 f :=
  range_add8 f 48

theorem freq_range_prefix006 {α : Type*} (f : ℕ → List α) :
    (List.range 56).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ []))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step006 f).trans
      (congrArg (fun xs => xs ++ freqBlock006 f) (freq_range_prefix005 f)))

theorem freq_range_step007 {α : Type*} (f : ℕ → List α) :
    (List.range 64).flatMap f = (List.range 56).flatMap f ++ freqBlock007 f :=
  range_add8 f 56

theorem freq_range_prefix007 {α : Type*} (f : ℕ → List α) :
    (List.range 64).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ [])))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step007 f).trans
      (congrArg (fun xs => xs ++ freqBlock007 f) (freq_range_prefix006 f)))

theorem freq_range_step008 {α : Type*} (f : ℕ → List α) :
    (List.range 72).flatMap f = (List.range 64).flatMap f ++ freqBlock008 f :=
  range_add8 f 64

theorem freq_range_prefix008 {α : Type*} (f : ℕ → List α) :
    (List.range 72).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ []))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step008 f).trans
      (congrArg (fun xs => xs ++ freqBlock008 f) (freq_range_prefix007 f)))

theorem freq_range_step009 {α : Type*} (f : ℕ → List α) :
    (List.range 80).flatMap f = (List.range 72).flatMap f ++ freqBlock009 f :=
  range_add8 f 72

theorem freq_range_prefix009 {α : Type*} (f : ℕ → List α) :
    (List.range 80).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ [])))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step009 f).trans
      (congrArg (fun xs => xs ++ freqBlock009 f) (freq_range_prefix008 f)))

theorem freq_range_step010 {α : Type*} (f : ℕ → List α) :
    (List.range 88).flatMap f = (List.range 80).flatMap f ++ freqBlock010 f :=
  range_add8 f 80

theorem freq_range_prefix010 {α : Type*} (f : ℕ → List α) :
    (List.range 88).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ []))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step010 f).trans
      (congrArg (fun xs => xs ++ freqBlock010 f) (freq_range_prefix009 f)))

theorem freq_range_step011 {α : Type*} (f : ℕ → List α) :
    (List.range 96).flatMap f = (List.range 88).flatMap f ++ freqBlock011 f :=
  range_add8 f 88

theorem freq_range_prefix011 {α : Type*} (f : ℕ → List α) :
    (List.range 96).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ [])))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step011 f).trans
      (congrArg (fun xs => xs ++ freqBlock011 f) (freq_range_prefix010 f)))

theorem freq_range_step012 {α : Type*} (f : ℕ → List α) :
    (List.range 104).flatMap f = (List.range 96).flatMap f ++ freqBlock012 f :=
  range_add8 f 96

theorem freq_range_prefix012 {α : Type*} (f : ℕ → List α) :
    (List.range 104).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ []))))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step012 f).trans
      (congrArg (fun xs => xs ++ freqBlock012 f) (freq_range_prefix011 f)))

theorem freq_range_step013 {α : Type*} (f : ℕ → List α) :
    (List.range 112).flatMap f = (List.range 104).flatMap f ++ freqBlock013 f :=
  range_add8 f 104

theorem freq_range_prefix013 {α : Type*} (f : ℕ → List α) :
    (List.range 112).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ (freqBlock013 f ++ [])))))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step013 f).trans
      (congrArg (fun xs => xs ++ freqBlock013 f) (freq_range_prefix012 f)))

theorem freq_range_step014 {α : Type*} (f : ℕ → List α) :
    (List.range 120).flatMap f = (List.range 112).flatMap f ++ freqBlock014 f :=
  range_add8 f 112

theorem freq_range_prefix014 {α : Type*} (f : ℕ → List α) :
    (List.range 120).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ (freqBlock013 f ++ (freqBlock014 f ++ []))))))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step014 f).trans
      (congrArg (fun xs => xs ++ freqBlock014 f) (freq_range_prefix013 f)))

theorem freq_range_step015 {α : Type*} (f : ℕ → List α) :
    (List.range 128).flatMap f = (List.range 120).flatMap f ++ freqBlock015 f :=
  range_add8 f 120

theorem freq_range_prefix015 {α : Type*} (f : ℕ → List α) :
    (List.range 128).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ (freqBlock013 f ++ (freqBlock014 f ++ (freqBlock015 f ++ [])))))))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step015 f).trans
      (congrArg (fun xs => xs ++ freqBlock015 f) (freq_range_prefix014 f)))

theorem freq_range_step016 {α : Type*} (f : ℕ → List α) :
    (List.range 136).flatMap f = (List.range 128).flatMap f ++ freqBlock016 f :=
  range_add8 f 128

theorem freq_range_prefix016 {α : Type*} (f : ℕ → List α) :
    (List.range 136).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ (freqBlock013 f ++ (freqBlock014 f ++ (freqBlock015 f ++ (freqBlock016 f ++ []))))))))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step016 f).trans
      (congrArg (fun xs => xs ++ freqBlock016 f) (freq_range_prefix015 f)))

theorem freq_range_step017 {α : Type*} (f : ℕ → List α) :
    (List.range 144).flatMap f = (List.range 136).flatMap f ++ freqBlock017 f :=
  range_add8 f 136

theorem freq_range_prefix017 {α : Type*} (f : ℕ → List α) :
    (List.range 144).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ (freqBlock013 f ++ (freqBlock014 f ++ (freqBlock015 f ++ (freqBlock016 f ++ (freqBlock017 f ++ [])))))))))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step017 f).trans
      (congrArg (fun xs => xs ++ freqBlock017 f) (freq_range_prefix016 f)))

theorem freq_range_step018 {α : Type*} (f : ℕ → List α) :
    (List.range 152).flatMap f = (List.range 144).flatMap f ++ freqBlock018 f :=
  range_add8 f 144

theorem freq_range_prefix018 {α : Type*} (f : ℕ → List α) :
    (List.range 152).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ (freqBlock013 f ++ (freqBlock014 f ++ (freqBlock015 f ++ (freqBlock016 f ++ (freqBlock017 f ++ (freqBlock018 f ++ []))))))))))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step018 f).trans
      (congrArg (fun xs => xs ++ freqBlock018 f) (freq_range_prefix017 f)))

theorem freq_range_step019 {α : Type*} (f : ℕ → List α) :
    (List.range 160).flatMap f = (List.range 152).flatMap f ++ freqBlock019 f :=
  range_add8 f 152

theorem freq_range_prefix019 {α : Type*} (f : ℕ → List α) :
    (List.range 160).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ (freqBlock013 f ++ (freqBlock014 f ++ (freqBlock015 f ++ (freqBlock016 f ++ (freqBlock017 f ++ (freqBlock018 f ++ (freqBlock019 f ++ [])))))))))))))))))))) := by
  simpa only [List.append_assoc, List.append_nil] using
    ((freq_range_step019 f).trans
      (congrArg (fun xs => xs ++ freqBlock019 f) (freq_range_prefix018 f)))

def freqLiteral : List (ℚ × ℚ) :=
  (freqLiteralBlock000 ++ (freqLiteralBlock001 ++ (freqLiteralBlock002 ++ (freqLiteralBlock003 ++ (freqLiteralBlock004 ++ (freqLiteralBlock005 ++ (freqLiteralBlock006 ++ (freqLiteralBlock007 ++ (freqLiteralBlock008 ++ (freqLiteralBlock009 ++ (freqLiteralBlock010 ++ (freqLiteralBlock011 ++ (freqLiteralBlock012 ++ (freqLiteralBlock013 ++ (freqLiteralBlock014 ++ (freqLiteralBlock015 ++ (freqLiteralBlock016 ++ (freqLiteralBlock017 ++ (freqLiteralBlock018 ++ (freqLiteralBlock019 ++ []))))))))))))))))))))

theorem range160_expand {α : Type*} (f : ℕ → List α) :
    (List.range 160).flatMap f = (freqBlock000 f ++ (freqBlock001 f ++ (freqBlock002 f ++ (freqBlock003 f ++ (freqBlock004 f ++ (freqBlock005 f ++ (freqBlock006 f ++ (freqBlock007 f ++ (freqBlock008 f ++ (freqBlock009 f ++ (freqBlock010 f ++ (freqBlock011 f ++ (freqBlock012 f ++ (freqBlock013 f ++ (freqBlock014 f ++ (freqBlock015 f ++ (freqBlock016 f ++ (freqBlock017 f ++ (freqBlock018 f ++ (freqBlock019 f ++ [])))))))))))))))))))) :=
  freq_range_prefix019 f

theorem freq_eq : freqTerms = freqLiteral := by
  change (List.range 160).flatMap freqPair = freqLiteral
  exact (range160_expand freqPair).trans
    (congrArg₂ List.append freq_block_eq000 (congrArg₂ List.append freq_block_eq001 (congrArg₂ List.append freq_block_eq002 (congrArg₂ List.append freq_block_eq003 (congrArg₂ List.append freq_block_eq004 (congrArg₂ List.append freq_block_eq005 (congrArg₂ List.append freq_block_eq006 (congrArg₂ List.append freq_block_eq007 (congrArg₂ List.append freq_block_eq008 (congrArg₂ List.append freq_block_eq009 (congrArg₂ List.append freq_block_eq010 (congrArg₂ List.append freq_block_eq011 (congrArg₂ List.append freq_block_eq012 (congrArg₂ List.append freq_block_eq013 (congrArg₂ List.append freq_block_eq014 (congrArg₂ List.append freq_block_eq015 (congrArg₂ List.append freq_block_eq016 (congrArg₂ List.append freq_block_eq017 (congrArg₂ List.append freq_block_eq018 (congrArg₂ List.append freq_block_eq019 (rfl : ([] : List (ℚ × ℚ)) = [])))))))))))))))))))))

def literalTerms : List (ℚ × ℚ) := baseLiteral ++ pinLiteral ++ freqLiteral

theorem wetaTerms_eq : wetaTerms = literalTerms := by
  exact congrArg₂ List.append (congrArg₂ List.append base_eq pin_eq) freq_eq

end Li2Lean.P0.CA.Pinned.Root127TermsEq

end

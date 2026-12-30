# notes 15-18 — GSTGraphV2SeededPrefix.lean (132), GSTGraphV2SixAdicOntologicalGeometry.lean (70), GSTGraphV2SixAdicOntologicalGeometryLaws.lean (232), GSTGraphV2SixAdicOntologicalGeometryTest.lean (39) — all compile
## 15 SeededPrefix (imports GSTGraphV2InfiniteControl; set_options 1e6/1e7; namespace GSTGraphV2SeededPrefix; opens GSTU2DEventTransport)
Purpose: lossless seeded-prefix coordinates (the complete lower ternary prefix D is retained exactly, unlike a local carry label); strip laws.
- def seededResidue (D k x q : Nat) : Nat := D + 3^k * (x % 3^q)
- def seededCarry (D k x q : Nat) : Nat := (4 * seededResidue D k x q) / 3^(k+q)
- def seededDigit (x q : Nat) : Nat := (x / 3^q) % 3
- def SeedHappy (D k x q : Nat) : Prop := HappyCell (seededCarry D k x q) (seededDigit x q)
- theorem seededResidue_strip (D k x q : Nat) : seededResidue D k x (q+1) = seededResidue (D + 3^k * (x % 3)) (k+1) (x / 3) q
- theorem seededCarry_strip (D k x q : Nat) : seededCarry D k x (q+1) = seededCarry (D + 3^k * (x % 3)) (k+1) (x / 3) q
- theorem seededDigit_strip (x q : Nat) : seededDigit x (q+1) = seededDigit (x / 3) q
- theorem seedHappy_strip (D k x q : Nat) : SeedHappy D k x (q+1) ↔ SeedHappy (D + 3^k * (x % 3)) (k+1) (x / 3) q
- theorem seedHappy_zero_iff (x q : Nat) : SeedHappy 0 0 x q ↔ HappyCell (GSTCanonicalSevenAxisBridge.carry4 x q) (GSTCanonicalSevenAxisBridge.digit3 x q)
- theorem seededCarry_one_one (x q : Nat) : seededCarry 1 1 x q = GSTGraphV2InfiniteControl.seededCarry 1 x q
- theorem seedHappy_one_iff (x q : Nat) : SeedHappy 1 1 x q ↔ HappyCell (GSTGraphV2InfiniteControl.seededCarry 1 x q) (GSTCanonicalSevenAxisBridge.digit3 x q)
## 16 SixAdicOntologicalGeometry (imports GSTGraphV2NonEuclidean; NO set_option; namespace GSTGraphV2SixAdicOntologicalGeometry; opens GSTGraphV2NonEuclidean) — definitions only
Purpose: six-adic resolution layer on the non-Euclidean ontology; no eighth axis; base six = synchronized dyadic/triadic resolution scale; exact divisibility, no real-valued metric, no analytic completion.
- def SixAdicIsoAt (k : Nat) (x y : Int) : Prop := ∃ q : Int, x - y = (6 : Int) ^ k * q
- def DyadicShadowAt (k : Nat) (x y : Int) : Prop := ∃ q : Int, x - y = (2 : Int) ^ k * q
- def TriadicShadowAt (k : Nat) (x y : Int) : Prop := ∃ q : Int, x - y = (3 : Int) ^ k * q
- def SixAdicBall (k : Nat) (c : Int) : Set Int := {x | SixAdicIsoAt k x c}
- def sixChildCenter (k : Nat) (c : Int) (j : Fin 6) : Int := c + (j.val : Int) * (6 : Int) ^ k
- def GraphIsoAt (k : Nat) (G H : GSTGraphV2NonEuclidean.Graph) : Prop := SixAdicIsoAt k (G.energy : Int) (H.energy : Int)
- def physicalEnergy (P : GSTGraphV2NonEuclidean.PhysicalProjection) : Int := (4 : Int) ^ P.x4Phase * (P.sourceEnergy : Int)
- def PhysicalProjectionIsoAt (k : Nat) (P Q : PhysicalProjection) : Prop := SixAdicIsoAt k (physicalEnergy P) (physicalEnergy Q)
- structure ResolvedGraph where ambient : GSTGraphV2NonEuclidean.Graph; resolution : Nat
- def resolvedVertex (G : ResolvedGraph) (p : Nat) : GSTGraphV2NonEuclidean.Vertex := GSTGraphV2NonEuclidean.vertex G.ambient p
## 17 SixAdicOntologicalGeometryLaws (imports the Geometry file; NO set_option; namespace GSTGraphV2SixAdicOntologicalGeometryLaws)
- theorem six_iso_refl (k : Nat) (x : Int) : SixAdicIsoAt k x x
- theorem six_iso_symm {k : Nat} {x y : Int} (h : SixAdicIsoAt k x y) : SixAdicIsoAt k y x
- theorem six_iso_trans {k : Nat} {x y z : Int} (hxy : SixAdicIsoAt k x y) (hyz : SixAdicIsoAt k y z) : SixAdicIsoAt k x z
- theorem six_iso_nonarchimedean {k : Nat} {x y z : Int} (hxy : SixAdicIsoAt k x y) (hyz : SixAdicIsoAt k y z) : SixAdicIsoAt k x z   (threshold form of strong triangle law)
- theorem six_iso_translate (k : Nat) (a x y : Int) (h : SixAdicIsoAt k x y) : SixAdicIsoAt k (a + x) (a + y)
- theorem six_iso_neg (k : Nat) (x y : Int) (h : SixAdicIsoAt k x y) : SixAdicIsoAt k (-x) (-y)
- theorem six_iso_mul (k : Nat) (a x y : Int) (h : SixAdicIsoAt k x y) : SixAdicIsoAt k (a * x) (a * y)
- theorem six_iso_scale_six {k : Nat} {x y : Int} (h : SixAdicIsoAt k x y) : SixAdicIsoAt (k + 1) (6 * x) (6 * y)
- theorem six_iso_weaken {k : Nat} {x y : Int} (h : SixAdicIsoAt (k + 1) x y) : SixAdicIsoAt k x y
- theorem six_iso_to_dyadic {k : Nat} {x y : Int} (h : SixAdicIsoAt k x y) : DyadicShadowAt k x y
- theorem six_iso_to_triadic {k : Nat} {x y : Int} (h : SixAdicIsoAt k x y) : TriadicShadowAt k x y
- theorem six_ball_center (k : Nat) (c : Int) : c ∈ SixAdicBall k c
- theorem six_ball_recenter {k : Nat} {c x : Int} (hxc : x ∈ SixAdicBall k c) : SixAdicBall k x = SixAdicBall k c
- theorem intersecting_equal_radius_balls_eq {k : Nat} {c d : Int} (h : (SixAdicBall k c ∩ SixAdicBall k d).Nonempty) : SixAdicBall k c = SixAdicBall k d
- theorem six_ball_nested (k : Nat) (c : Int) : SixAdicBall (k + 1) c ⊆ SixAdicBall k c
- theorem six_child_center_in_parent (k : Nat) (c : Int) (j : Fin 6) : sixChildCenter k c j ∈ SixAdicBall k c
- theorem six_child_centers_injective (k : Nat) (c : Int) : Function.Injective (sixChildCenter k c)
- theorem graph_iso_refl (k : Nat) (G : Graph) : GraphIsoAt k G G;  theorem graph_iso_symm;  theorem graph_iso_trans
- theorem x4_chart_preserves_six_iso (k t E F : Nat) (h : SixAdicIsoAt k (E : Int) (F : Int)) : SixAdicIsoAt k ((4 : Int) ^ t * (E : Int)) ((4 : Int) ^ t * (F : Int))   (x4 phase chart is six-adically non-expansive)
- theorem physical_projection_iso_exact (k E F N M t s p q : Nat) : PhysicalProjectionIsoAt k (projectPhysicalCell E N t p) (projectPhysicalCell F M s q) ↔ SixAdicIsoAt k ((4 : Int) ^ t * (E : Int)) ((4 : Int) ^ s * (F : Int))   (rfl)
- theorem resolved_vertex_axes_exact (G : ResolvedGraph) (p : Nat) : (resolvedVertex G p).axes = axes G.ambient.energy G.ambient.horizon p   (rfl)
- theorem resolved_vertex_exact (G : ResolvedGraph) (p : Nat) : resolvedVertex G p = vertex G.ambient p   (rfl)
## 18 SixAdicOntologicalGeometryTest (imports the Laws file; namespace GSTGraphV2SixAdicOntologicalGeometryTest) — 5 `example`s re-using the laws (refl, nonarchimedean, child center in parent, injective, x4 chart), 8 #check.

module

public import Grp7.Rec016
public import Grp7.Rec016b

@[expose] public section

/-!
# Record 016 (The DICTO Truncated-Icosahedral Hecatodihedron `H`, §§2–3): corners, the apices' dodecahedron, rhombus
angles, the k6tI incidences and the Shield height

Frame: the golden cycle's (× 228). Proved exactly: `TI`'s 60 corners all at `|x|² = rT2` (the paper's `1.5315`), the 20
Shield apices at `rA2` (`1.6057`) (`corner_radii`, `radii_unit`); the apices are `(9 − 9φ/2)` times the corners of the golden
cycle's regular dodecahedron `D′` (`apex_dp`); nearest apices at squared distance `eA`, `(3/φ²)²` in the paper's units: 30
pairs, three at each apex, all other pairs farther (`apex_edges`, `apex_edge_unit`); each rhombus has diagonals² `sP` and `eA`,
so its angles have cosines `±(89 − 18φ)/109` (56.68° and 123.32°) by the law of cosines (`rhombus_diags`, `rhombus_cos`);
every pentagon holds no apex, every rhombus two (opposite), every triangle one, and each apex is the pole of a hexagon of
`TI` holding the face's other corners (`face_apices`, `pyramids`): the faces of Conway's k6tI on `TI`; and **the Shield
height**: for each of the 30 hexagon–hexagon edges `a b` of `TI` with the two apices `u v` across it, the triangles `a b (s u)`
and `a b (s v)` (apices moved along their axes by the factor `s > 0`) lie in one plane exactly when `s = 1` (`shield_height`).

With Claude (Anthropic).
-/

namespace Grp7.Rec016c

open Set DictoHeptahedraProof DictoNesting Grp7.Rec009 Grp7.Rec016 Grp7.Rec016b

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Squared radii (× 228²) of `TI`'s corners and of the apices; squared apex edge. -/
def rT2 : ZP := (142956, -12996)
def rA2 : ZP := (701784, -350892)
def eA : ZP := (2339280, -1403568)

/-- **Two corner distances**: `TI`'s corners at `rT2`, the apices at `rA2`. -/
theorem corner_radii : ∀ j, (zvDot (hP j) (hP j) = rT2 ∧ ∃ k, tiP k = hP j) ∨
    (zvDot (hP j) (hP j) = rA2 ∧ ∀ k, tiP k ≠ hP j) := by
  decide +kernel

/-- In the paper's units: `11/4 − φ/4` (≈ 1.5315²) and `27/2 − 27φ/4` (≈ 1.6057²). -/
theorem radii_unit : ev rT2 / 228 ^ 2 = 11 / 4 - gold / 4 ∧ ev rA2 / 228 ^ 2 = 27 / 2 - 27 * gold / 4 := by
  constructor <;> · simp only [rT2, rA2, ev]; push_cast; ring

def apexIdx : Fin 20 → Fin 80 := ![0, 1, 3, 4, 6, 7, 8, 9, 36, 37, 42, 43, 70, 71, 72, 73, 75, 76, 78, 79]
def hhE : Fin 30 → Fin 80 × Fin 80 × Fin 80 × Fin 80 := ![(29, 51, 37, 43), (47, 21, 72, 4), (19, 45, 4, 70), (56, 66, 6, 79), (32, 58, 75, 7), (35, 61, 76, 8), (14, 27, 9, 36), (12, 22, 72, 0), (62, 49, 36, 73), (65, 52, 43, 70), (31, 16, 42, 7), (67, 57, 79, 7), (59, 33, 6, 76), (38, 39, 0, 78), (48, 63, 72, 37), (20, 46, 3, 73), (53, 64, 71, 42), (17, 30, 6, 43), (55, 69, 9, 78), (26, 15, 37, 8), (2, 5, 4, 3), (23, 13, 0, 73), (44, 18, 71, 3), (28, 50, 42, 36), (11, 25, 71, 1), (41, 40, 1, 79), (24, 10, 1, 70), (60, 34, 9, 75), (68, 54, 78, 8), (74, 77, 75, 76)]

theorem apex_idx : ∀ j, (∀ k, tiP k ≠ hP j) ↔ ∃ m, apexIdx m = j := by decide +kernel

/-- **The apices are a regular dodecahedron**: `(9 − 9φ/2)` times the corners of the golden cycle's `D′`. -/
theorem apex_dp : (∀ m, ∃ k, zvSmul (2, 0) (hP (apexIdx m)) = zvSmul (18, -9) (dpP k)) ∧
    (∀ k, ∃ m, zvSmul (2, 0) (hP (apexIdx m)) = zvSmul (18, -9) (dpP k)) := by
  constructor <;> decide +kernel

def aD (m n : Fin 20) : ZP := Rec016.d2 (hP (apexIdx m)) (hP (apexIdx n))
def aEdges : List (Fin 20 × Fin 20) :=
  ((List.finRange 20).flatMap fun m => (List.finRange 20).map fun n => (m, n)).filter
    fun e => decide (e.1 < e.2) && decide (aD e.1 e.2 = eA)

/-- **The dodecahedron's edges**: 30 pairs of apices at squared distance `eA`, three at each apex; every other pair of
distinct apices is farther apart. -/
theorem apex_edges : aEdges.length = 30 ∧
    (∀ m, ((List.finRange 20).filter fun n => decide (aD m n = eA)).length = 3) ∧
    (∀ m n, m ≠ n → aD m n = eA ∨ zpPos (zpSub (aD m n) eA) = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

lemma three_div_gold_sq : (3 / gold ^ 2) ^ 2 = 45 - 27 * gold := by
  have hg : gold ^ 2 = gold + 1 := by linear_combination gold_sq
  have hp : 0 < gold := by linarith [one_lt_gold]
  rw [div_pow, div_eq_iff (by positivity)]
  linear_combination (27 * gold ^ 3 - 18 * gold ^ 2 + 9 * gold - 9) * hg

/-- The apex edge in the paper's units is `3/φ²` (≈ 1.14590). -/
theorem apex_edge_unit : ev eA / 228 ^ 2 = (3 / gold ^ 2) ^ 2 := by
  rw [three_div_gold_sq]; simp only [eA, ev]; push_cast; ring

/-- **Rhombus diagonals**: `sP` (between the two corners of `TI`) and `eA` (between the two apices). -/
theorem rhombus_diags : ∀ i, (VolH.fL i).length = 4 →
    (diag i 0 = sP ∧ diag i 1 = eA) ∨ (diag i 0 = eA ∧ diag i 1 = sP) := by
  decide +kernel

/-- **Rhombus angles** by the law of cosines (`d² = 2 s² (1 − cos)` in a rhombus of side `s`): the angle facing the short
diagonal has cosine `(89 − 18φ)/109` (≈ 56.68°), the one facing the long diagonal `−(89 − 18φ)/109` (≈ 123.32°). -/
theorem rhombus_cos : ev sP = 2 * ev sR * (1 - (89 - 18 * gold) / 109) ∧
    ev eA = 2 * ev sR * (1 + (89 - 18 * gold) / 109) := by
  have hg : gold ^ 2 = gold + 1 := by linear_combination gold_sq
  constructor
  · simp only [sP, sR, ev]; push_cast; linear_combination (13099968 / 109 : ℝ) * hg
  · simp only [eA, sR, ev]; push_cast; linear_combination (-13099968 / 109 : ℝ) * hg

/-- Whether corner `j` of `H` is an apex (not a corner of `TI`). -/
def isApex (j : Fin 80) : Bool := (List.finRange 60).all fun k => decide (tiP k ≠ hP j)
def apexCount (i : Fin 102) : ℕ := ((VolH.fL i).filter isApex).length

/-- **The k6tI incidences**: no apex on a pentagon, two opposite apices on a rhombus, one apex on a triangle. -/
theorem face_apices : ∀ i, ((VolH.fL i).length = 5 ∧ apexCount i = 0) ∨
    ((VolH.fL i).length = 4 ∧ apexCount i = 2 ∧
      ((isApex ((VolH.fL i).getD 0 0) ∧ isApex ((VolH.fL i).getD 2 0)) ∨
        (isApex ((VolH.fL i).getD 1 0) ∧ isApex ((VolH.fL i).getD 3 0)))) ∨
    ((VolH.fL i).length = 3 ∧ apexCount i = 1) := by
  decide +kernel

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
/-- **The pyramids**: each apex on a face is the pole of a hexagon of `TI` whose plane holds every corner of `TI` on that
face. -/
theorem pyramids : ∀ i, ∀ j ∈ VolH.fL i, isApex j = true → ∃ h, tiOn h = 6 ∧ pkP h = hP j ∧
    ∀ j' ∈ VolH.fL i, isApex j' = false → zvDot (tiA h) (hP j') = tiB h := by
  decide +kernel

/-- The triple product `x · (y × z)`. -/
def trip (x y z : Fin 3 → ℝ) : ℝ :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)
def ztrip (x y z : ZV) : ZP :=
  zpAdd (zpSub (zpMul x.1 (zpSub (zpMul y.2.1 z.2.2) (zpMul y.2.2 z.2.1)))
    (zpMul x.2.1 (zpSub (zpMul y.1 z.2.2) (zpMul y.2.2 z.1))))
    (zpMul x.2.2 (zpSub (zpMul y.1 z.2.1) (zpMul y.2.1 z.1)))

lemma trip_evV (x y z : ZV) : trip (evV x) (evV y) (evV z) = ev (ztrip x y z) := by
  simp [trip, ztrip, evV]
  try ring

lemma trip_scale (B A U V : Fin 3 → ℝ) (s : ℝ) :
    trip (B - A) (s • U - A) (s • V - A) = s * (s * trip (B - A) U V - (trip (B - A) A V + trip (B - A) U A)) := by
  simp only [trip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The rhombi as hexagon–hexagon edges `a b` of `TI` with the apices `u v` across them. -/
theorem hhE_ok : ∀ k, ∃ i, (VolH.fL i).length = 4 ∧ (hhE k).1 ∈ VolH.fL i ∧ (hhE k).2.1 ∈ VolH.fL i ∧
    (hhE k).2.2.1 ∈ VolH.fL i ∧ (hhE k).2.2.2 ∈ VolH.fL i ∧ isApex (hhE k).1 = false ∧ isApex (hhE k).2.1 = false ∧
    isApex (hhE k).2.2.1 = true ∧ isApex (hhE k).2.2.2 = true := by
  decide +kernel

theorem hhE_inj : ∀ k l, (hhE k).2.2 = (hhE l).2.2 → k = l := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- **Where the midsphere touches**: for each triangle and each rhombus, the touch point `qc i` is the midpoint of the
face's two corners of `TI`: for a triangle the midpoint of its base, a boundary edge; for a rhombus the midpoint of its
short diagonal, the rhombus's centre. -/
theorem touch_mid : ∀ i, (VolH.fL i).length = 3 ∨ (VolH.fL i).length = 4 → ∃ a ∈ VolH.fL i, ∃ b ∈ VolH.fL i,
    a ≠ b ∧ isApex a = false ∧ isApex b = false ∧ zvSmul (2, 0) (qc i) = zvAdd (hP a) (hP b) := by
  decide +kernel

/-- The corners of `H` on both planes `h1`, `h2` of `TI`. -/
def hexPair (h1 h2 : Fin 32) : List (Fin 80) :=
  (List.finRange 80).filter fun j => decide (zvDot (tiA h1) (hP j) = tiB h1) && decide (zvDot (tiA h2) (hP j) = tiB h2)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- **`hhE` covers every hexagon–hexagon edge of `TI`, with the poles of its two hexagons**: for any two hexagon planes
`h1 < h2` of `TI` and any two corners `a < b` of `H` on both, some entry of `hhE` is the edge `a b` (in either order)
with the apices `pkP h1`, `pkP h2` (in either order); and exactly 30 pairs of hexagon planes share two corners. -/
theorem hhE_cover : (∀ h1 h2 : Fin 32, h1 < h2 → tiOn h1 = 6 → tiOn h2 = 6 →
    ∀ a ∈ hexPair h1 h2, ∀ b ∈ hexPair h1 h2, a < b → ∃ k,
      (((hhE k).1 = a ∧ (hhE k).2.1 = b) ∨ ((hhE k).1 = b ∧ (hhE k).2.1 = a)) ∧
      ((hP (hhE k).2.2.1 = pkP h1 ∧ hP (hhE k).2.2.2 = pkP h2) ∨ (hP (hhE k).2.2.1 = pkP h2 ∧ hP (hhE k).2.2.2 = pkP h1))) ∧
    ((List.finRange 32).flatMap fun h1 => (List.finRange 32).filter fun h2 => decide (h1 < h2) && decide (tiOn h1 = 6) &&
      decide (tiOn h2 = 6) && decide ((hexPair h1 h2).length = 2)).length = 30 := by
  constructor <;> decide +kernel

def pT (k : Fin 30) : ZP :=
  ztrip (zvSub (hP (hhE k).2.1) (hP (hhE k).1)) (hP (hhE k).2.2.1) (hP (hhE k).2.2.2)
def qT (k : Fin 30) : ZP :=
  zpAdd (ztrip (zvSub (hP (hhE k).2.1) (hP (hhE k).1)) (hP (hhE k).1) (hP (hhE k).2.2.2))
    (ztrip (zvSub (hP (hhE k).2.1) (hP (hhE k).1)) (hP (hhE k).2.2.1) (hP (hhE k).1))

lemma pq_check : ∀ k, pT k = qT k ∧ (zpPos (pT k) = true ∨ zpPos (zpNeg (pT k)) = true) := by decide +kernel

/-- **The Shield height**: across each of the 30 hexagon–hexagon edges `a b` of `TI`, with the apices `u`, `v` of the two
Shields moved along their axes to `s u`, `s v` (`s > 0`), the two triangles `a b (s u)` and `a b (s v)` lie in one plane
(the triple product of `b − a`, `s u − a`, `s v − a` vanishes) exactly when `s = 1`, the apices of `H`. -/
theorem shield_height : ∀ k, ∀ s : ℝ, 0 < s →
    (trip (evV (hP (hhE k).2.1) - evV (hP (hhE k).1)) (s • evV (hP (hhE k).2.2.1) - evV (hP (hhE k).1))
      (s • evV (hP (hhE k).2.2.2) - evV (hP (hhE k).1)) = 0 ↔ s = 1) := by
  intro k s hs
  obtain ⟨hpq, hpos⟩ := pq_check k
  have hne : ev (pT k) ≠ 0 := by
    rcases hpos with h | h
    · exact (ev_pos h).ne'
    · have := ev_pos h; rw [ev_neg] at this; linarith
  have key : trip (evV (hP (hhE k).2.1) - evV (hP (hhE k).1)) (s • evV (hP (hhE k).2.2.1) - evV (hP (hhE k).1))
      (s • evV (hP (hhE k).2.2.2) - evV (hP (hhE k).1)) = s * (s * ev (pT k) - ev (qT k)) := by
    rw [trip_scale, ← evV_sub, trip_evV, trip_evV, trip_evV]
    simp only [pT, qT, ev_add]
  rw [key, ← hpq]
  constructor
  · intro h
    have h1 : s * ev (pT k) - ev (pT k) = 0 := (mul_eq_zero.mp h).resolve_left hs.ne'
    have h2 : (s - 1) * ev (pT k) = 0 := by linear_combination h1
    linarith [(mul_eq_zero.mp h2).resolve_right hne]
  · rintro rfl; ring

/-- **Euler's formula** for the solid: its 80 distinct corners, 180 edges and 102 distinct face planes give
`V − E + F = 2`. -/
theorem euler : ((List.ofFn hP).dedup.length : ℤ) - edges.length + ((List.ofFn fun i => (hA i, hB i)).dedup.length : ℤ) = 2 := by
  have h1 : (List.ofFn hP).dedup.length = 80 := by decide +kernel
  have h2 : (List.ofFn fun i => (hA i, hB i)).dedup.length = 102 := by decide +kernel
  rw [h1, h2, edge_count.1]; norm_num

/-- **The paper's decimals**: the corner distances `√(11/4 − φ/4)` and `√(27/2 − 27φ/4)` round to 1.5315 and 1.6057. -/
theorem radii_decimals : (1.53145 : ℝ) < Real.sqrt (11 / 4 - gold / 4) ∧ Real.sqrt (11 / 4 - gold / 4) < 1.53155 ∧
    (1.60565 : ℝ) < Real.sqrt (27 / 2 - 27 * gold / 4) ∧ Real.sqrt (27 / 2 - 27 * gold / 4) < 1.60575 := by
  have h5a : (2.2360679 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5b : Real.sqrt 5 < 2.2360680 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hg : gold = (1 + Real.sqrt 5) / 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num), hg]; linarith
  · rw [Real.sqrt_lt' (by norm_num), hg]; linarith
  · rw [Real.lt_sqrt (by norm_num), hg]; linarith
  · rw [Real.sqrt_lt' (by norm_num), hg]; linarith

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- **`H` is `TI` with a Shield pyramid raised on each hexagon**: on each of `TI`'s 20 hexagon planes the pole `pkP h`
is a corner of `H` that is not a corner of `TI` and lies beyond that plane; every corner of `H` that is not a corner of
`TI` is such a pole; and `H` is the hull of `TI`'s corners and these 20 apices. -/
theorem shield_construction :
    (∀ h, tiOn h = 6 → (∃ j, hP j = pkP h ∧ ∀ k, tiP k ≠ hP j) ∧
      zpPos (zpSub (zvDot (tiA h) (pkP h)) (tiB h)) = true) ∧
    (∀ j, (∀ k, tiP k ≠ hP j) → ∃ h, tiOn h = 6 ∧ pkP h = hP j) ∧
    cornerSolid hP = convexHull ℝ (evV '' (Set.range tiP ∪ apices)) :=
  ⟨by decide +kernel, by decide +kernel, h_hull⟩

end Grp7.Rec016c

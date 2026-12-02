import SpatialG1664.Asymptotic
import SpatialG1664.Certs0
import SpatialG1664.Certs1
import SpatialG1664.Certs2
import SpatialG1664.Certs3
import SpatialG1664.Certs4
import SpatialG1664.Certs5
import SpatialG1664.Certs6
import SpatialG1664.Certs7
import SpatialG1664.Certs8
import SpatialG1664.Certs9

/-!
# Assembly of All 390 Positive-$K_4$ and 780 $SE(3)$-Distinct Minimally Rigid Embeddings of $G_{1664}$

Combines the 10 parallel pure-kernel Krawczyk shards (`Certs0..Certs9`, 390 roots sorted strictly
in coordinate 0 with adjacent gap `> 2r = 2^-27`), proves strict injectivity in $O(N)$ kernel steps,
and doubles via $z$-reflection across the base triangle `(baseP0, baseP1, baseP2)` to obtain
**780 pairwise distinct, minimally infinitesimally rigid $SE(3)$-normalized real embeddings**.
-/

namespace SpatialG1664

def allC : Fin 390 → List Int := fun i =>
  match i.val / 39 with
  | 0 => shardC_0.getD (i.val % 39) []
  | 1 => shardC_1.getD (i.val % 39) []
  | 2 => shardC_2.getD (i.val % 39) []
  | 3 => shardC_3.getD (i.val % 39) []
  | 4 => shardC_4.getD (i.val % 39) []
  | 5 => shardC_5.getD (i.val % 39) []
  | 6 => shardC_6.getD (i.val % 39) []
  | 7 => shardC_7.getD (i.val % 39) []
  | 8 => shardC_8.getD (i.val % 39) []
  | _ => shardC_9.getD (i.val % 39) []

def allA : Fin 390 → List (List Int) := fun i =>
  match i.val / 39 with
  | 0 => shardA_0.getD (i.val % 39) []
  | 1 => shardA_1.getD (i.val % 39) []
  | 2 => shardA_2.getD (i.val % 39) []
  | 3 => shardA_3.getD (i.val % 39) []
  | 4 => shardA_4.getD (i.val % 39) []
  | 5 => shardA_5.getD (i.val % 39) []
  | 6 => shardA_6.getD (i.val % 39) []
  | 7 => shardA_7.getD (i.val % 39) []
  | 8 => shardA_8.getD (i.val % 39) []
  | _ => shardA_9.getD (i.val % 39) []

theorem allCerts_ok (i : Fin 390) : checkCert (allC i) (allA i) = true := by
  unfold allC allA
  have hq : i.val / 39 < 10 := by omega
  have hr : i.val % 39 < 39 := Nat.mod_lt _ (by decide)
  let k : Fin 39 := ⟨i.val % 39, hr⟩
  match hdiv : i.val / 39 with
  | 0 => exact shard_0_ok k
  | 1 => exact shard_1_ok k
  | 2 => exact shard_2_ok k
  | 3 => exact shard_3_ok k
  | 4 => exact shard_4_ok k
  | 5 => exact shard_5_ok k
  | 6 => exact shard_6_ok k
  | 7 => exact shard_7_ok k
  | 8 => exact shard_8_ok k
  | 9 => exact shard_9_ok k
  | n + 10 => omega

/-- O(N) strict separation check in coordinate 0 (`c_{i}[0] + TWO_R_SC < c_{i+1}[0]`). -/
def checkSortedCoord0 : List Int → Bool
  | a :: b :: rest => (a + TWO_R_SC < b) && checkSortedCoord0 (b :: rest)
  | _ => true

def allCoord0 : List Int :=
  (List.finRange 390).map (fun i => listAt (allC i) 0)

set_option maxRecDepth 4096 in
theorem allCoord0_strict : checkSortedCoord0 allCoord0 = true := by decide

private lemma checkSortedCoord0_lt : ∀ (xs : List Int),
    checkSortedCoord0 xs = true →
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →
      xs[i]'hi + TWO_R_SC < xs[j]'hj
  | [], _, _, _, hi, _, _ => by simp at hi
  | [_], _, _, _, hi, hj, hij => by simp at hi hj; omega
  | a :: b :: rest, h, i, j, hi, hj, hij => by
    simp only [checkSortedCoord0, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hab, hrest⟩
    have ih := checkSortedCoord0_lt (b :: rest) hrest
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => simpa using hab
        | succ j'' =>
          have hstep := ih 0 (j'' + 1) (by simp) (Nat.lt_of_succ_lt_succ hj) (by omega)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep ⊢
          have hpos : (0 : Int) < TWO_R_SC := by unfold TWO_R_SC BC BR; decide
          omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

private lemma allC_coord0_lt {i j : Fin 390} (hij : i < j) :
    listAt (allC i) 0 + TWO_R_SC < listAt (allC j) 0 := by
  have h := checkSortedCoord0_lt allCoord0 allCoord0_strict i.val j.val
    (by simp [allCoord0]) (by simp [allCoord0]) hij
  simpa [allCoord0] using h

/-- All 390 positively oriented $K_4$-fixed real embeddings of $G_{1664}$, each unconditionally
certified minimally infinitesimally rigid (both infinitesimally rigid and edge-independent). -/
theorem g1664_has_390_posK4_minimally_rigid_embeddings :
    ∃ emb : Fin 390 → (Fin 10 → R3),
      Function.Injective emb ∧
      (∀ i, IsPosK4Embedding (emb i)) ∧
      (∀ i, IsInfinitesimallyRigid G1664Edges (emb i)) ∧
      (∀ i, RigidityMapSurjective G1664Edges (emb i)) := by
  have hex : ∀ i : Fin 390, ∃ x : Vec18,
      x ∈ Metric.closedBall (certMid (allC i)) R_RAD ∧
      (∀ r : Fin 18, F x r = 0) ∧
      (∀ v : Vec18, (∀ r : Fin 18, (∑ k : Fin 18, DF x r k * v k) = 0) → v = 0) :=
    fun i => checkCert_sound (allC i) (allA i) (allCerts_ok i)
  choose xs hball hF hDF using hex
  refine ⟨fun i => unpackEmb (xs i), ?_, fun i => isPosK4Embedding_of_F_zero (hF i),
    fun i => (minimallyRigid_of_DF_injective (hDF i)).1,
    fun i => (minimallyRigid_of_DF_injective (hDF i)).2⟩
  -- Strict injectivity from sorted coordinate 0 with gap > 2 * R_RAD
  have hlt_x4 : ∀ {i j : Fin 390}, i < j → (unpackEmb (xs i) 4).1 < (unpackEmb (xs j) 4).1 := by
    intro i j hij
    have hint := allC_coord0_lt hij
    have hR : (listAt (allC i) 0 : ℝ) + (TWO_R_SC : ℝ) < (listAt (allC j) 0 : ℝ) := by
      exact_mod_cast hint
    have hSC : (0 : ℝ) < (SC : ℝ) := sc_pos
    have hmid : certMid (allC i) 0 + 2 * R_RAD < certMid (allC j) 0 := by
      unfold certMid
      have h2r : 2 * R_RAD = (TWO_R_SC : ℝ) / (SC : ℝ) := by
        unfold R_RAD TWO_R_SC SR SC BC BR; norm_num
      rw [h2r, ← add_div]
      exact div_lt_div_of_pos_right hR hSC
    have hi1 : |xs i 0 - certMid (allC i) 0| ≤ R_RAD :=
      le_trans (dist_le_pi_dist (xs i) (certMid (allC i)) 0) (Metric.mem_closedBall.mp (hball i))
    have hj1 : |xs j 0 - certMid (allC j) 0| ≤ R_RAD :=
      le_trans (dist_le_pi_dist (xs j) (certMid (allC j)) 0) (Metric.mem_closedBall.mp (hball j))
    rw [abs_le] at hi1 hj1
    have hx4 : ∀ x : Vec18, (unpackEmb x 4).1 = x 0 := fun _ => by simp [unpackEmb]
    rw [hx4, hx4]
    linarith
  intro i j hEq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h := hlt_x4 hij
    have h4 := congrArg (fun E : Fin 10 → R3 => (E 4).1) hEq
    linarith
  · rfl
  · have h := hlt_x4 hji
    have h4 := congrArg (fun E : Fin 10 → R3 => (E 4).1) hEq
    linarith

/-- All **780** pairwise distinct $SE(3)$-normalized real embeddings of $G_{1664}$ (390 with
`z_3 = +141` and 390 mirror reflections with `z_3 = -141`), EVERY ONE minimally infinitesimally rigid. -/
theorem g1664_has_780_minimally_rigid_embeddings :
    ∃ emb : Fin 780 → (Fin 10 → R3),
      Function.Injective emb ∧
      (∀ i, IsNormalizedEmbedding (emb i)) ∧
      (∀ i, IsInfinitesimallyRigid G1664Edges (emb i)) ∧
      (∀ i, RigidityMapSurjective G1664Edges (emb i)) := by
  rcases g1664_has_390_posK4_minimally_rigid_embeddings with ⟨e390, hinj, hpos, hrig, hsurj⟩
  let e780 : Fin 780 → (Fin 10 → R3) := fun i =>
    if h : i.val < 390 then e390 ⟨i.val, h⟩
    else reflectZ (e390 ⟨i.val - 390, by omega⟩)
  refine ⟨e780, ?_, ?_, ?_, ?_⟩
  · intro i j hEq
    by_cases hi : i.val < 390 <;> by_cases hj : j.val < 390
    · simp only [e780, hi, hj, ↓reduceDIte] at hEq
      have hfin := hinj hEq
      have hv := congrArg Fin.val hfin
      exact Fin.ext hv
    · simp only [e780, hi, hj, ↓reduceDIte] at hEq
      exact absurd hEq (reflectZ_ne_posK4 (hpos _) (hpos _))
    · simp only [e780, hi, hj, ↓reduceDIte] at hEq
      exact absurd hEq.symm (reflectZ_ne_posK4 (hpos _) (hpos _))
    · simp only [e780, hi, hj, ↓reduceDIte] at hEq
      have hfin := hinj (reflectZ_injective hEq)
      have hv := congrArg Fin.val hfin
      ext; dsimp at hv; omega
  · intro i; unfold e780; split_ifs with hi
    · exact (hpos _).1
    · exact reflectZ_isNormalizedEmbedding (hpos _).1
  · intro i; unfold e780; split_ifs with hi
    · exact hrig _
    · exact reflectZ_infinitesimallyRigid _ (hrig _)
  · intro i; unfold e780; split_ifs with hi
    · exact hsurj _
    · exact reflectZ_rigidityMapSurjective _ (hsurj _)

end SpatialG1664

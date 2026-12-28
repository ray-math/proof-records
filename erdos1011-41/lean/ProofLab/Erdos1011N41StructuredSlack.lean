import ProofLab.Erdos1011N41StructuredAllRows

namespace ProofLab.Erdos1011N41

theorem structuredHits_eq_cross (F : Finset Nat) (I : Nat) :
    structuredHits F I = (erdos1011CrossCount F I : Int) := by
  unfold structuredHits erdos1011CrossCount
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro J hJ
  by_cases h : I &&& J = 0 <;> simp [h]

theorem structuredHits_le_card (F : Finset Nat) (I : Nat) :
    structuredHits F I ≤ (F.card : Int) := by
  rw [structuredHits_eq_cross]
  unfold erdos1011CrossCount
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ F)

theorem structured_surplus_le_weightA (A B : Finset Nat)
    (h : Erdos1011DegreeCompatible A B) : erdos1011Surplus A B ≤ erdos1011Weight A := by
  unfold erdos1011Surplus erdos1011Weight erdos1011MaskSize
  rw [← erdos1011_cross_double_count A B]
  have hs : (∑ J ∈ B, (erdos1011Weight16 J : Int)) ≤ ∑ J ∈ B, (erdos1011CrossCount A J : Int) := by
    apply Finset.sum_le_sum
    intro J hJ
    exact_mod_cast h.2 J hJ
  omega

theorem structured_surplus_le_weightB (A B : Finset Nat)
    (h : Erdos1011DegreeCompatible A B) : erdos1011Surplus A B ≤ erdos1011Weight B := by
  unfold erdos1011Surplus erdos1011Weight erdos1011MaskSize
  have hs : (∑ I ∈ A, (erdos1011Weight16 I : Int)) ≤ ∑ I ∈ A, (erdos1011CrossCount B I : Int) := by
    apply Finset.sum_le_sum
    intro I hI
    exact_mod_cast h.1 I hI
  omega

def structuredExcess (P : Finset Nat) (J : Nat) : Int :=
  (erdos1011CrossCount P J : Int) - erdos1011Weight16 J

theorem structured_slack_one {A B P : Finset Nat} {t : Int}
    (hp : P ⊆ A) (hd : Erdos1011DegreeCompatible A B)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hsur : t ≤ erdos1011Surplus A B)
    (hw : erdos1011Weight P ≤ t+1)
    {J : Nat} (hJ : J ∈ B) (hpos : 0 < structuredExcess P J) :
    erdos1011Weight P = t+1 ∧ erdos1011Slack P B = 1 ∧
      erdos1011Surplus A B = t ∧
      structuredExcess P J = 1 ∧
      (∀ K ∈ B, K ≠ J → structuredExcess P K = 0) ∧
      (∀ I ∈ A, I ∉ P → erdos1011CrossCount B I = erdos1011Weight16 I) := by
  classical
  have hnon : ∀ K ∈ B, 0 ≤ structuredExcess P K := by
    intro K hK
    unfold structuredExcess
    have hh := Int.ofNat_le.mpr (hdom K hK)
    omega
  have hsl : erdos1011Slack P B = ∑ K ∈ B, structuredExcess P K := rfl
  have hsingle : structuredExcess P J ≤ erdos1011Slack P B := by
    rw [hsl, ← Finset.sum_erase_add _ _ hJ]
    have hnon' : 0 ≤ ∑ K ∈ B.erase J, structuredExcess P K :=
      Finset.sum_nonneg (fun K hK => hnon K (Finset.mem_of_mem_erase hK))
    omega
  have hupper := erdos1011_surplus_le_weight_sub_slack A B P hp hd.1
  have hW_eq : erdos1011Weight P = t+1 := by omega
  have hsl_eq : erdos1011Slack P B = 1 := by omega
  have hsur_eq : erdos1011Surplus A B = t := by omega
  have hJ_eq : structuredExcess P J = 1 := by omega
  have hothers : ∀ K ∈ B, K ≠ J → structuredExcess P K = 0 := by
    intro K hK hne
    have hzero : (∑ K ∈ B.erase J, structuredExcess P K) = 0 := by
      have he := Finset.sum_erase_add B (structuredExcess P) hJ
      rw [← hsl, hsl_eq, hJ_eq] at he
      omega
    have hk0 := hnon K hK
    have hk1 : structuredExcess P K ≤ ∑ L ∈ B.erase J, structuredExcess P L := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne, hK⟩)]
      have hl : 0 ≤ ∑ L ∈ (B.erase J).erase K, structuredExcess P L :=
        Finset.sum_nonneg (fun L hL => hnon L (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hL)))
      omega
    omega
  refine ⟨hW_eq,hsl_eq,hsur_eq,hJ_eq,hothers,?_⟩
  intro I hI hiP
  have heq := erdos1011_surplus_eq A B P hp
  rw [hW_eq,hsl_eq,hsur_eq] at heq
  unfold erdos1011MaskSize at heq
  have hsum : (∑ I ∈ A \ P, ((erdos1011Weight16 I : Int) - erdos1011CrossCount B I)) = 0 := by omega
  have hn : ∀ K ∈ A \ P, (erdos1011Weight16 K : Int) - erdos1011CrossCount B K ≤ 0 := by
    intro K hK
    have hk := Int.ofNat_le.mpr (hd.1 K (Finset.mem_sdiff.mp hK).1)
    unfold erdos1011MaskSize at hk
    omega
  have hi := Finset.mem_sdiff.mpr ⟨hI, hiP⟩
  have he := Finset.sum_erase_add (A \ P) (fun K => (erdos1011Weight16 K : Int) - erdos1011CrossCount B K) hi
  rw [hsum] at he
  have hn' : (∑ K ∈ (A \ P).erase I, ((erdos1011Weight16 K : Int) - erdos1011CrossCount B K)) ≤ 0 :=
    Finset.sum_nonpos (fun K hK => hn K (Finset.mem_of_mem_erase hK))
  have hni := hn I hi
  omega

#print axioms structuredHits_eq_cross
#print axioms structuredHits_le_card
#print axioms structured_surplus_le_weightA
#print axioms structured_surplus_le_weightB
#print axioms structured_slack_one
end ProofLab.Erdos1011N41

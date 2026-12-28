import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range245Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 4, 2, 30⟩,
  ⟨245, 4, 4, 0, 28⟩,
  ⟨245, 5, 4, 2, 46⟩,
  ⟨245, 16, 4, 2, 30⟩,
  ⟨245, 17, 4, 4, 46⟩,
  ⟨245, 20, 4, 2, 46⟩,
  ⟨245, 21, 4, 4, 56⟩,
  ⟨245, 32, 4, 4, 30⟩,
  ⟨245, 33, 4, 4, 48⟩,
  ⟨245, 36, 4, 4, 46⟩,
  ⟨245, 37, 3, 5, 58⟩,
  ⟨245, 64, 4, 4, 30⟩,
  ⟨245, 68, 4, 4, 46⟩,
  ⟨245, 80, 4, 4, 48⟩,
  ⟨245, 84, 3, 5, 58⟩,
  ⟨245, 128, 4, 4, 30⟩,
  ⟨245, 129, 3, 5, 47⟩,
  ⟨245, 132, 4, 4, 46⟩,
  ⟨245, 133, 2, 6, 56⟩,
  ⟨245, 144, 3, 5, 47⟩,
  ⟨245, 145, 2, 6, 52⟩,
  ⟨245, 148, 2, 6, 56⟩,
  ⟨245, 149, 2, 6, 58⟩,
  ⟨245, 160, 2, 6, 44⟩,
  ⟨245, 161, 2, 6, 52⟩,
  ⟨245, 164, 2, 6, 52⟩,
  ⟨245, 165, 2, 6, 58⟩,
  ⟨245, 192, 2, 6, 44⟩,
  ⟨245, 196, 2, 6, 52⟩,
  ⟨245, 208, 2, 6, 52⟩,
  ⟨245, 212, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range245Keys : erdos1011PriceN41FreshS8L7Range245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range245Domain 245 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range245Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 246) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range245Keys erdos1011PriceN41FreshS8L7Range245Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range245

end ProofLab.Erdos1011N41

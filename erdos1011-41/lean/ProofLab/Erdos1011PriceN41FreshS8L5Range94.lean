import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range94Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range94Table : List Erdos1011PriceWitness := [
  ⟨94, 2, 6, 4, 36⟩,
  ⟨94, 4, 6, 6, 36⟩,
  ⟨94, 8, 6, 6, 36⟩,
  ⟨94, 10, 6, 6, 56⟩,
  ⟨94, 16, 6, 4, 36⟩,
  ⟨94, 18, 6, 6, 56⟩,
  ⟨94, 20, 6, 6, 56⟩,
  ⟨94, 64, 6, 6, 36⟩,
  ⟨94, 66, 6, 6, 56⟩,
  ⟨94, 68, 4, 8, 56⟩,
  ⟨94, 72, 4, 8, 56⟩,
  ⟨94, 74, 4, 8, 64⟩,
  ⟨94, 80, 6, 6, 56⟩,
  ⟨94, 82, 6, 8, 66⟩,
  ⟨94, 84, 4, 8, 64⟩,
  ⟨95, 1, 4, 4, 36⟩,
  ⟨95, 2, 4, 4, 36⟩,
  ⟨95, 4, 4, 4, 36⟩,
  ⟨95, 5, 4, 6, 54⟩,
  ⟨95, 8, 4, 4, 36⟩,
  ⟨95, 9, 4, 6, 54⟩,
  ⟨95, 10, 4, 6, 54⟩,
  ⟨95, 16, 4, 4, 36⟩,
  ⟨95, 18, 4, 6, 54⟩,
  ⟨95, 20, 4, 6, 54⟩,
  ⟨95, 64, 4, 4, 36⟩,
  ⟨95, 65, 4, 6, 54⟩,
  ⟨95, 66, 4, 6, 54⟩,
  ⟨95, 68, 4, 6, 54⟩,
  ⟨95, 69, 4, 8, 68⟩,
  ⟨95, 72, 4, 6, 54⟩,
  ⟨95, 73, 4, 8, 68⟩,
  ⟨95, 74, 4, 8, 68⟩,
  ⟨95, 80, 4, 6, 54⟩,
  ⟨95, 82, 4, 8, 68⟩,
  ⟨95, 84, 4, 8, 68⟩,
  ⟨96, 32, 8, 8, 16⟩,
  ⟨96, 64, 8, 8, 16⟩,
  ⟨96, 96, 0, 10, 20⟩]

theorem erdos1011PriceN41FreshS8L5Range94Keys : erdos1011PriceN41FreshS8L5Range94Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range94Domain 94 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range94Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range94Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range94 {R J : Nat}
    (hR : 94 ≤ R ∧ R < 97) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range94Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range94Keys erdos1011PriceN41FreshS8L5Range94Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range94

end ProofLab.Erdos1011N41

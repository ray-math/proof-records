import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range94Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range94Table : List Erdos1011PriceWitness := [
  ⟨94, 2, 6, 4, 34⟩,
  ⟨94, 4, 6, 6, 34⟩,
  ⟨94, 8, 6, 6, 34⟩,
  ⟨94, 10, 4, 6, 52⟩,
  ⟨94, 16, 6, 4, 34⟩,
  ⟨94, 18, 6, 6, 52⟩,
  ⟨94, 20, 4, 6, 52⟩,
  ⟨94, 64, 6, 2, 32⟩,
  ⟨94, 66, 6, 4, 52⟩,
  ⟨94, 68, 4, 6, 52⟩,
  ⟨94, 72, 4, 6, 52⟩,
  ⟨94, 74, 4, 6, 60⟩,
  ⟨94, 80, 6, 4, 52⟩,
  ⟨94, 82, 6, 6, 60⟩,
  ⟨94, 84, 4, 6, 60⟩,
  ⟨95, 1, 4, 4, 32⟩,
  ⟨95, 2, 4, 4, 32⟩,
  ⟨95, 4, 4, 4, 32⟩,
  ⟨95, 5, 4, 6, 50⟩,
  ⟨95, 8, 4, 4, 32⟩,
  ⟨95, 9, 3, 6, 50⟩,
  ⟨95, 10, 4, 6, 50⟩,
  ⟨95, 16, 4, 2, 32⟩,
  ⟨95, 17, 4, 4, 50⟩,
  ⟨95, 18, 4, 4, 50⟩,
  ⟨95, 20, 4, 4, 50⟩,
  ⟨95, 21, 3, 6, 62⟩,
  ⟨95, 64, 4, 2, 32⟩,
  ⟨95, 66, 4, 4, 50⟩,
  ⟨95, 68, 4, 4, 50⟩,
  ⟨95, 72, 4, 4, 50⟩,
  ⟨95, 74, 3, 6, 62⟩,
  ⟨95, 80, 4, 4, 50⟩,
  ⟨95, 82, 4, 6, 62⟩,
  ⟨95, 84, 4, 6, 62⟩,
  ⟨96, 32, 8, 8, 16⟩,
  ⟨96, 64, 8, 8, 16⟩]

theorem erdos1011PriceN41FreshS8L7Range94Keys : erdos1011PriceN41FreshS8L7Range94Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range94Domain 94 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range94Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range94Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range94 {R J : Nat}
    (hR : 94 ≤ R ∧ R < 97) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range94Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range94Keys erdos1011PriceN41FreshS8L7Range94Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range94

end ProofLab.Erdos1011N41

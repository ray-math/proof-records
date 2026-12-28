import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range235Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range235Table : List Erdos1011PriceWitness := [
  ⟨235, 1, 4, 4, 30⟩,
  ⟨235, 2, 4, 2, 30⟩,
  ⟨235, 8, 4, 0, 28⟩,
  ⟨235, 9, 4, 4, 46⟩,
  ⟨235, 10, 4, 2, 46⟩,
  ⟨235, 32, 4, 2, 30⟩,
  ⟨235, 33, 4, 4, 48⟩,
  ⟨235, 34, 4, 4, 46⟩,
  ⟨235, 40, 4, 2, 46⟩,
  ⟨235, 41, 3, 5, 58⟩,
  ⟨235, 42, 4, 4, 56⟩,
  ⟨235, 64, 4, 4, 30⟩,
  ⟨235, 66, 4, 4, 48⟩,
  ⟨235, 72, 4, 4, 46⟩,
  ⟨235, 74, 3, 5, 58⟩,
  ⟨235, 128, 4, 4, 30⟩,
  ⟨235, 129, 2, 6, 44⟩,
  ⟨235, 130, 3, 5, 47⟩,
  ⟨235, 136, 4, 4, 46⟩,
  ⟨235, 137, 2, 6, 52⟩,
  ⟨235, 138, 2, 6, 56⟩,
  ⟨235, 160, 3, 5, 47⟩,
  ⟨235, 161, 2, 6, 52⟩,
  ⟨235, 162, 2, 6, 52⟩,
  ⟨235, 168, 2, 6, 56⟩,
  ⟨235, 169, 2, 6, 58⟩,
  ⟨235, 170, 2, 6, 58⟩,
  ⟨235, 192, 2, 6, 44⟩,
  ⟨235, 194, 2, 6, 52⟩,
  ⟨235, 200, 2, 6, 52⟩,
  ⟨235, 202, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range235Keys : erdos1011PriceN41FreshS8L7Range235Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range235Domain 235 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range235Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range235Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range235 {R J : Nat}
    (hR : 235 ≤ R ∧ R < 236) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range235Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range235Keys erdos1011PriceN41FreshS8L7Range235Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range235

end ProofLab.Erdos1011N41

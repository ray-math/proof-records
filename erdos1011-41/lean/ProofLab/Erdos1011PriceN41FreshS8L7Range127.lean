import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range127Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range127Table : List Erdos1011PriceWitness := [
  ⟨127, 1, 3, 3, 28⟩,
  ⟨127, 2, 3, 3, 28⟩,
  ⟨127, 4, 3, 3, 28⟩,
  ⟨127, 5, 3, 5, 46⟩,
  ⟨127, 8, 3, 3, 28⟩,
  ⟨127, 9, 3, 4, 46⟩,
  ⟨127, 10, 3, 5, 46⟩,
  ⟨127, 16, 3, 3, 28⟩,
  ⟨127, 17, 3, 4, 46⟩,
  ⟨127, 18, 3, 4, 46⟩,
  ⟨127, 20, 3, 5, 46⟩,
  ⟨127, 21, 3, 6, 60⟩,
  ⟨127, 32, 3, 3, 28⟩,
  ⟨127, 33, 3, 5, 46⟩,
  ⟨127, 34, 3, 4, 46⟩,
  ⟨127, 36, 3, 4, 46⟩,
  ⟨127, 37, 3, 6, 60⟩,
  ⟨127, 40, 3, 5, 46⟩,
  ⟨127, 41, 3, 6, 60⟩,
  ⟨127, 42, 3, 6, 60⟩,
  ⟨127, 64, 3, 3, 28⟩,
  ⟨127, 66, 3, 5, 46⟩,
  ⟨127, 68, 3, 4, 46⟩,
  ⟨127, 72, 3, 4, 46⟩,
  ⟨127, 74, 3, 6, 60⟩,
  ⟨127, 80, 3, 5, 46⟩,
  ⟨127, 82, 3, 6, 60⟩,
  ⟨127, 84, 3, 6, 60⟩,
  ⟨128, 128, 0, 8, 8⟩,
  ⟨129, 1, 8, 6, 14⟩,
  ⟨129, 128, 6, 8, 14⟩,
  ⟨129, 129, 0, 8, 16⟩,
  ⟨130, 2, 8, 6, 14⟩,
  ⟨130, 128, 6, 8, 14⟩,
  ⟨130, 130, 0, 8, 16⟩,
  ⟨131, 1, 6, 6, 20⟩,
  ⟨131, 2, 6, 6, 20⟩,
  ⟨131, 128, 6, 6, 20⟩,
  ⟨131, 129, 6, 8, 28⟩,
  ⟨131, 130, 6, 8, 28⟩]

theorem erdos1011PriceN41FreshS8L7Range127Keys : erdos1011PriceN41FreshS8L7Range127Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range127Domain 127 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range127Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range127Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range127 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 132) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range127Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range127Keys erdos1011PriceN41FreshS8L7Range127Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range127

end ProofLab.Erdos1011N41

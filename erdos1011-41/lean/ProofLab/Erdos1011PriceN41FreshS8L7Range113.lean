import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range113Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range113Table : List Erdos1011PriceWitness := [
  ⟨113, 1, 6, 6, 28⟩,
  ⟨113, 16, 6, 6, 28⟩,
  ⟨113, 17, 6, 6, 42⟩,
  ⟨113, 32, 6, 6, 28⟩,
  ⟨113, 33, 6, 8, 42⟩,
  ⟨113, 64, 6, 6, 28⟩,
  ⟨113, 80, 6, 8, 42⟩,
  ⟨114, 2, 6, 4, 30⟩,
  ⟨114, 16, 6, 6, 30⟩,
  ⟨114, 18, 6, 6, 42⟩,
  ⟨114, 32, 6, 8, 28⟩,
  ⟨114, 34, 6, 8, 42⟩,
  ⟨114, 64, 6, 6, 30⟩,
  ⟨114, 66, 6, 6, 44⟩,
  ⟨114, 80, 6, 6, 44⟩,
  ⟨114, 82, 6, 8, 46⟩,
  ⟨115, 1, 6, 6, 30⟩,
  ⟨115, 2, 6, 4, 30⟩,
  ⟨115, 16, 6, 4, 30⟩,
  ⟨115, 17, 4, 6, 48⟩,
  ⟨115, 18, 4, 6, 48⟩,
  ⟨115, 32, 6, 6, 30⟩,
  ⟨115, 33, 4, 6, 48⟩,
  ⟨115, 34, 4, 6, 48⟩,
  ⟨115, 64, 6, 6, 30⟩,
  ⟨115, 66, 4, 6, 48⟩,
  ⟨115, 80, 4, 6, 48⟩,
  ⟨115, 82, 4, 6, 56⟩,
  ⟨116, 4, 6, 4, 30⟩,
  ⟨116, 16, 6, 6, 30⟩,
  ⟨116, 20, 6, 6, 44⟩,
  ⟨116, 32, 6, 8, 28⟩,
  ⟨116, 36, 6, 8, 42⟩,
  ⟨116, 64, 6, 6, 30⟩,
  ⟨116, 68, 6, 6, 42⟩,
  ⟨116, 80, 6, 6, 44⟩,
  ⟨116, 84, 6, 8, 46⟩]

theorem erdos1011PriceN41FreshS8L7Range113Keys : erdos1011PriceN41FreshS8L7Range113Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range113Domain 113 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range113Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range113Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range113 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 117) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range113Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range113Keys erdos1011PriceN41FreshS8L7Range113Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range113

end ProofLab.Erdos1011N41

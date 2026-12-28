import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range213Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range213Table : List Erdos1011PriceWitness := [
  ⟨213, 1, 6, 4, 32⟩,
  ⟨213, 4, 6, 2, 30⟩,
  ⟨213, 5, 4, 4, 48⟩,
  ⟨213, 16, 6, 2, 30⟩,
  ⟨213, 17, 4, 4, 46⟩,
  ⟨213, 20, 4, 4, 46⟩,
  ⟨213, 21, 4, 4, 54⟩,
  ⟨213, 64, 6, 4, 32⟩,
  ⟨213, 68, 4, 4, 46⟩,
  ⟨213, 80, 4, 4, 48⟩,
  ⟨213, 84, 4, 4, 54⟩,
  ⟨213, 128, 4, 6, 28⟩,
  ⟨213, 129, 3, 6, 41⟩,
  ⟨213, 132, 4, 6, 42⟩,
  ⟨213, 133, 2, 6, 48⟩,
  ⟨213, 144, 4, 6, 42⟩,
  ⟨213, 145, 2, 6, 44⟩,
  ⟨213, 148, 2, 6, 48⟩,
  ⟨213, 149, 0, 8, 48⟩,
  ⟨213, 192, 3, 6, 41⟩,
  ⟨213, 196, 2, 6, 44⟩,
  ⟨213, 208, 2, 6, 48⟩,
  ⟨213, 212, 0, 8, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range213Keys : erdos1011PriceN41FreshS8L7Range213Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range213Domain 213 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range213Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range213Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range213 {R J : Nat}
    (hR : 213 ≤ R ∧ R < 214) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range213Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range213Keys erdos1011PriceN41FreshS8L7Range213Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range213

end ProofLab.Erdos1011N41

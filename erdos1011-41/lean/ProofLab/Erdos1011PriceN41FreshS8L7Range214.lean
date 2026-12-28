import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range214Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range214Table : List Erdos1011PriceWitness := [
  ⟨214, 2, 6, 4, 32⟩,
  ⟨214, 4, 6, 4, 32⟩,
  ⟨214, 16, 6, 2, 30⟩,
  ⟨214, 18, 4, 4, 46⟩,
  ⟨214, 20, 4, 4, 48⟩,
  ⟨214, 64, 6, 2, 30⟩,
  ⟨214, 66, 4, 4, 48⟩,
  ⟨214, 68, 4, 4, 46⟩,
  ⟨214, 80, 4, 4, 46⟩,
  ⟨214, 82, 4, 4, 54⟩,
  ⟨214, 84, 4, 4, 54⟩,
  ⟨214, 128, 4, 6, 28⟩,
  ⟨214, 130, 3, 6, 41⟩,
  ⟨214, 132, 3, 6, 41⟩,
  ⟨214, 144, 4, 6, 42⟩,
  ⟨214, 146, 2, 6, 44⟩,
  ⟨214, 148, 2, 6, 48⟩,
  ⟨214, 192, 4, 6, 42⟩,
  ⟨214, 194, 2, 6, 48⟩,
  ⟨214, 196, 2, 6, 44⟩,
  ⟨214, 208, 2, 6, 48⟩,
  ⟨214, 210, 0, 8, 48⟩,
  ⟨214, 212, 0, 8, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range214Keys : erdos1011PriceN41FreshS8L7Range214Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range214Domain 214 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range214Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range214Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range214 {R J : Nat}
    (hR : 214 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range214Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range214Keys erdos1011PriceN41FreshS8L7Range214Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range214

end ProofLab.Erdos1011N41

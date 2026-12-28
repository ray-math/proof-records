import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range234Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range234Table : List Erdos1011PriceWitness := [
  ⟨234, 2, 6, 2, 30⟩,
  ⟨234, 8, 6, 2, 30⟩,
  ⟨234, 10, 4, 4, 46⟩,
  ⟨234, 32, 6, 4, 32⟩,
  ⟨234, 34, 4, 4, 46⟩,
  ⟨234, 40, 4, 4, 48⟩,
  ⟨234, 42, 4, 4, 54⟩,
  ⟨234, 64, 6, 4, 32⟩,
  ⟨234, 66, 4, 4, 48⟩,
  ⟨234, 72, 4, 4, 46⟩,
  ⟨234, 74, 4, 4, 54⟩,
  ⟨234, 128, 4, 6, 28⟩,
  ⟨234, 130, 4, 6, 42⟩,
  ⟨234, 136, 4, 6, 42⟩,
  ⟨234, 138, 2, 6, 48⟩,
  ⟨234, 160, 3, 6, 41⟩,
  ⟨234, 162, 2, 6, 44⟩,
  ⟨234, 168, 2, 6, 48⟩,
  ⟨234, 170, 0, 8, 48⟩,
  ⟨234, 192, 3, 6, 41⟩,
  ⟨234, 194, 2, 6, 48⟩,
  ⟨234, 200, 2, 6, 44⟩,
  ⟨234, 202, 0, 8, 48⟩]

theorem erdos1011PriceN41FreshS8L7Range234Keys : erdos1011PriceN41FreshS8L7Range234Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range234Domain 234 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range234Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range234Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range234 {R J : Nat}
    (hR : 234 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range234Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range234Keys erdos1011PriceN41FreshS8L7Range234Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range234

end ProofLab.Erdos1011N41

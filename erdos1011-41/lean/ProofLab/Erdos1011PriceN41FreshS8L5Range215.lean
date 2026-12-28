import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range215Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range215Table : List Erdos1011PriceWitness := [
  ⟨215, 1, 4, 4, 32⟩,
  ⟨215, 2, 4, 4, 32⟩,
  ⟨215, 4, 4, 2, 32⟩,
  ⟨215, 5, 4, 4, 50⟩,
  ⟨215, 16, 4, 2, 32⟩,
  ⟨215, 18, 4, 4, 50⟩,
  ⟨215, 20, 4, 4, 50⟩,
  ⟨215, 64, 4, 4, 32⟩,
  ⟨215, 65, 4, 6, 50⟩,
  ⟨215, 66, 4, 6, 50⟩,
  ⟨215, 68, 4, 4, 50⟩,
  ⟨215, 69, 4, 6, 62⟩,
  ⟨215, 80, 4, 4, 50⟩,
  ⟨215, 82, 4, 6, 62⟩,
  ⟨215, 84, 4, 6, 62⟩,
  ⟨215, 128, 4, 4, 32⟩,
  ⟨215, 129, 4, 6, 50⟩,
  ⟨215, 130, 4, 6, 50⟩,
  ⟨215, 132, 4, 4, 50⟩,
  ⟨215, 133, 4, 6, 62⟩,
  ⟨215, 144, 4, 4, 50⟩,
  ⟨215, 146, 4, 6, 62⟩,
  ⟨215, 148, 4, 6, 62⟩,
  ⟨215, 192, 4, 6, 50⟩,
  ⟨215, 193, 2, 8, 60⟩,
  ⟨215, 194, 2, 8, 60⟩,
  ⟨215, 196, 3, 7, 61⟩,
  ⟨215, 197, 2, 8, 64⟩,
  ⟨215, 208, 3, 7, 61⟩,
  ⟨215, 210, 2, 8, 64⟩,
  ⟨215, 212, 2, 8, 66⟩]

theorem erdos1011PriceN41FreshS8L5Range215Keys : erdos1011PriceN41FreshS8L5Range215Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range215Domain 215 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range215Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range215Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range215 {R J : Nat}
    (hR : 215 ≤ R ∧ R < 216) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range215Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range215Keys erdos1011PriceN41FreshS8L5Range215Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range215

end ProofLab.Erdos1011N41

import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range215Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range215Table : List Erdos1011PriceWitness := [
  ⟨215, 1, 4, 4, 30⟩,
  ⟨215, 2, 4, 4, 30⟩,
  ⟨215, 4, 4, 2, 30⟩,
  ⟨215, 5, 4, 4, 48⟩,
  ⟨215, 16, 4, 0, 28⟩,
  ⟨215, 17, 4, 4, 46⟩,
  ⟨215, 18, 4, 4, 46⟩,
  ⟨215, 20, 4, 2, 46⟩,
  ⟨215, 21, 3, 5, 58⟩,
  ⟨215, 64, 4, 2, 30⟩,
  ⟨215, 66, 4, 4, 48⟩,
  ⟨215, 68, 4, 4, 46⟩,
  ⟨215, 80, 4, 2, 46⟩,
  ⟨215, 82, 3, 5, 58⟩,
  ⟨215, 84, 4, 4, 56⟩,
  ⟨215, 128, 4, 4, 30⟩,
  ⟨215, 129, 2, 6, 44⟩,
  ⟨215, 130, 2, 6, 44⟩,
  ⟨215, 132, 3, 5, 47⟩,
  ⟨215, 133, 2, 6, 52⟩,
  ⟨215, 144, 4, 4, 46⟩,
  ⟨215, 145, 2, 6, 52⟩,
  ⟨215, 146, 2, 6, 52⟩,
  ⟨215, 148, 2, 6, 56⟩,
  ⟨215, 149, 2, 6, 58⟩,
  ⟨215, 192, 3, 5, 47⟩,
  ⟨215, 194, 2, 6, 52⟩,
  ⟨215, 196, 2, 6, 52⟩,
  ⟨215, 208, 2, 6, 56⟩,
  ⟨215, 210, 2, 6, 58⟩,
  ⟨215, 212, 2, 6, 58⟩]

theorem erdos1011PriceN41FreshS8L7Range215Keys : erdos1011PriceN41FreshS8L7Range215Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range215Domain 215 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range215Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range215Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range215 {R J : Nat}
    (hR : 215 ≤ R ∧ R < 216) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range215Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range215Keys erdos1011PriceN41FreshS8L7Range215Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range215

end ProofLab.Erdos1011N41

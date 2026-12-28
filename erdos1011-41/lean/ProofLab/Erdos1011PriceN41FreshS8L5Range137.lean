import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range137Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range137Table : List Erdos1011PriceWitness := [
  ⟨137, 1, 8, 6, 28⟩,
  ⟨137, 8, 8, 6, 28⟩,
  ⟨137, 9, 8, 8, 36⟩,
  ⟨137, 128, 6, 10, 26⟩,
  ⟨137, 129, 6, 10, 34⟩,
  ⟨137, 136, 6, 10, 34⟩,
  ⟨137, 137, 0, 10, 30⟩,
  ⟨138, 2, 8, 6, 28⟩,
  ⟨138, 8, 8, 6, 28⟩,
  ⟨138, 10, 8, 8, 36⟩,
  ⟨138, 128, 6, 10, 26⟩,
  ⟨138, 130, 6, 10, 34⟩,
  ⟨138, 136, 6, 10, 34⟩,
  ⟨138, 138, 0, 10, 30⟩,
  ⟨139, 1, 8, 6, 34⟩,
  ⟨139, 2, 8, 6, 34⟩,
  ⟨139, 8, 8, 4, 32⟩,
  ⟨139, 9, 8, 6, 50⟩,
  ⟨139, 10, 8, 6, 50⟩,
  ⟨139, 128, 6, 8, 32⟩,
  ⟨139, 129, 6, 8, 46⟩,
  ⟨139, 130, 6, 8, 46⟩,
  ⟨139, 136, 6, 8, 46⟩,
  ⟨139, 137, 6, 8, 50⟩,
  ⟨139, 138, 6, 8, 50⟩,
  ⟨140, 4, 8, 8, 26⟩,
  ⟨140, 8, 8, 8, 26⟩,
  ⟨140, 128, 8, 8, 26⟩,
  ⟨140, 132, 6, 10, 36⟩,
  ⟨140, 136, 6, 10, 36⟩]

theorem erdos1011PriceN41FreshS8L5Range137Keys : erdos1011PriceN41FreshS8L5Range137Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range137Domain 137 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range137Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range137Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range137 {R J : Nat}
    (hR : 137 ≤ R ∧ R < 141) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range137Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range137Keys erdos1011PriceN41FreshS8L5Range137Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range137

end ProofLab.Erdos1011N41

import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range179Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range179Table : List Erdos1011PriceWitness := [
  ⟨179, 1, 6, 6, 30⟩,
  ⟨179, 2, 6, 4, 30⟩,
  ⟨179, 16, 6, 4, 30⟩,
  ⟨179, 18, 4, 6, 48⟩,
  ⟨179, 32, 6, 6, 30⟩,
  ⟨179, 33, 4, 6, 48⟩,
  ⟨179, 34, 4, 6, 48⟩,
  ⟨179, 48, 4, 6, 48⟩,
  ⟨179, 50, 4, 6, 56⟩,
  ⟨179, 128, 6, 6, 30⟩,
  ⟨179, 129, 4, 6, 48⟩,
  ⟨179, 130, 4, 6, 48⟩,
  ⟨179, 144, 4, 6, 48⟩,
  ⟨179, 146, 4, 6, 56⟩,
  ⟨179, 160, 4, 6, 48⟩,
  ⟨179, 161, 3, 8, 56⟩,
  ⟨179, 162, 4, 8, 56⟩,
  ⟨179, 176, 4, 8, 56⟩,
  ⟨179, 178, 4, 8, 58⟩,
  ⟨180, 4, 8, 4, 30⟩,
  ⟨180, 16, 8, 4, 30⟩,
  ⟨180, 20, 6, 6, 44⟩,
  ⟨180, 32, 6, 8, 30⟩,
  ⟨180, 36, 6, 8, 44⟩,
  ⟨180, 48, 6, 8, 44⟩,
  ⟨180, 52, 6, 8, 46⟩,
  ⟨180, 128, 6, 8, 30⟩,
  ⟨180, 132, 6, 8, 44⟩,
  ⟨180, 144, 6, 8, 44⟩,
  ⟨180, 148, 6, 8, 46⟩,
  ⟨180, 160, 4, 8, 40⟩,
  ⟨180, 164, 2, 8, 44⟩,
  ⟨180, 176, 2, 8, 44⟩,
  ⟨180, 180, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range179Keys : erdos1011PriceN41FreshS8L5Range179Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range179Domain 179 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range179Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range179Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range179 {R J : Nat}
    (hR : 179 ≤ R ∧ R < 181) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range179Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range179Keys erdos1011PriceN41FreshS8L5Range179Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range179

end ProofLab.Erdos1011N41

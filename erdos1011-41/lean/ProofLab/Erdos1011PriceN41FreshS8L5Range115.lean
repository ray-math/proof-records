import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range115Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range115Table : List Erdos1011PriceWitness := [
  ⟨115, 1, 6, 6, 30⟩,
  ⟨115, 2, 6, 4, 30⟩,
  ⟨115, 16, 6, 4, 30⟩,
  ⟨115, 18, 4, 6, 48⟩,
  ⟨115, 32, 6, 6, 30⟩,
  ⟨115, 33, 4, 6, 48⟩,
  ⟨115, 34, 4, 6, 48⟩,
  ⟨115, 48, 4, 6, 48⟩,
  ⟨115, 50, 4, 6, 56⟩,
  ⟨115, 64, 6, 6, 30⟩,
  ⟨115, 65, 4, 6, 48⟩,
  ⟨115, 66, 4, 6, 48⟩,
  ⟨115, 80, 4, 6, 48⟩,
  ⟨115, 82, 4, 6, 56⟩,
  ⟨115, 96, 4, 6, 48⟩,
  ⟨115, 97, 3, 8, 56⟩,
  ⟨115, 98, 4, 8, 56⟩,
  ⟨115, 112, 4, 8, 56⟩,
  ⟨115, 114, 4, 8, 58⟩,
  ⟨116, 4, 8, 4, 30⟩,
  ⟨116, 16, 8, 4, 30⟩,
  ⟨116, 20, 6, 6, 44⟩,
  ⟨116, 32, 6, 8, 30⟩,
  ⟨116, 36, 6, 8, 44⟩,
  ⟨116, 48, 6, 8, 44⟩,
  ⟨116, 52, 6, 8, 46⟩,
  ⟨116, 64, 6, 8, 30⟩,
  ⟨116, 68, 6, 8, 44⟩,
  ⟨116, 80, 6, 8, 44⟩,
  ⟨116, 84, 6, 8, 46⟩,
  ⟨116, 96, 4, 8, 40⟩,
  ⟨116, 100, 2, 8, 44⟩,
  ⟨116, 112, 2, 8, 44⟩,
  ⟨116, 116, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range115Keys : erdos1011PriceN41FreshS8L5Range115Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range115Domain 115 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range115Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range115Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range115 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 117) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range115Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range115Keys erdos1011PriceN41FreshS8L5Range115Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range115

end ProofLab.Erdos1011N41

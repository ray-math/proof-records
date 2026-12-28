import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range211Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range211Table : List Erdos1011PriceWitness := [
  ⟨211, 1, 6, 6, 30⟩,
  ⟨211, 2, 6, 4, 30⟩,
  ⟨211, 16, 6, 4, 30⟩,
  ⟨211, 18, 4, 6, 48⟩,
  ⟨211, 64, 6, 6, 30⟩,
  ⟨211, 65, 4, 6, 48⟩,
  ⟨211, 66, 4, 6, 48⟩,
  ⟨211, 80, 4, 6, 48⟩,
  ⟨211, 82, 4, 6, 56⟩,
  ⟨211, 128, 6, 6, 30⟩,
  ⟨211, 129, 4, 6, 48⟩,
  ⟨211, 130, 4, 6, 48⟩,
  ⟨211, 144, 4, 6, 48⟩,
  ⟨211, 146, 4, 6, 56⟩,
  ⟨211, 192, 4, 6, 48⟩,
  ⟨211, 193, 3, 8, 56⟩,
  ⟨211, 194, 4, 8, 56⟩,
  ⟨211, 208, 4, 8, 56⟩,
  ⟨211, 210, 4, 8, 58⟩,
  ⟨212, 4, 8, 4, 30⟩,
  ⟨212, 16, 8, 4, 30⟩,
  ⟨212, 20, 6, 6, 44⟩,
  ⟨212, 64, 6, 8, 30⟩,
  ⟨212, 68, 6, 8, 44⟩,
  ⟨212, 80, 6, 8, 44⟩,
  ⟨212, 84, 6, 8, 46⟩,
  ⟨212, 128, 6, 8, 30⟩,
  ⟨212, 132, 6, 8, 44⟩,
  ⟨212, 144, 6, 8, 44⟩,
  ⟨212, 148, 6, 8, 46⟩,
  ⟨212, 192, 4, 8, 40⟩,
  ⟨212, 196, 2, 8, 44⟩,
  ⟨212, 208, 2, 8, 44⟩,
  ⟨212, 212, 0, 10, 40⟩]

theorem erdos1011PriceN41FreshS8L5Range211Keys : erdos1011PriceN41FreshS8L5Range211Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range211Domain 211 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range211Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range211Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range211 {R J : Nat}
    (hR : 211 ≤ R ∧ R < 213) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range211Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range211Keys erdos1011PriceN41FreshS8L5Range211Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range211

end ProofLab.Erdos1011N41

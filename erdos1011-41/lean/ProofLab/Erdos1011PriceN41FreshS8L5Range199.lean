import ProofLab.Erdos1011PriceN41FreshS8L5Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Range199Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L5Range199Table : List Erdos1011PriceWitness := [
  ⟨199, 1, 6, 4, 30⟩,
  ⟨199, 2, 6, 6, 30⟩,
  ⟨199, 4, 6, 4, 30⟩,
  ⟨199, 5, 4, 6, 48⟩,
  ⟨199, 64, 6, 6, 30⟩,
  ⟨199, 65, 4, 6, 48⟩,
  ⟨199, 66, 4, 6, 48⟩,
  ⟨199, 68, 4, 6, 48⟩,
  ⟨199, 69, 4, 6, 56⟩,
  ⟨199, 128, 6, 6, 30⟩,
  ⟨199, 129, 4, 6, 48⟩,
  ⟨199, 130, 4, 6, 48⟩,
  ⟨199, 132, 4, 6, 48⟩,
  ⟨199, 133, 4, 6, 56⟩,
  ⟨199, 192, 4, 6, 48⟩,
  ⟨199, 193, 4, 8, 56⟩,
  ⟨199, 194, 3, 8, 56⟩,
  ⟨199, 196, 4, 8, 56⟩,
  ⟨199, 197, 4, 8, 58⟩,
  ⟨200, 8, 8, 6, 22⟩,
  ⟨200, 64, 8, 8, 24⟩,
  ⟨200, 72, 8, 8, 32⟩,
  ⟨200, 128, 8, 8, 24⟩,
  ⟨200, 136, 8, 8, 32⟩,
  ⟨200, 192, 4, 10, 32⟩,
  ⟨200, 200, 0, 10, 30⟩]

theorem erdos1011PriceN41FreshS8L5Range199Keys : erdos1011PriceN41FreshS8L5Range199Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L5Range199Domain 199 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L5Range199Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceN41FreshS8L5Limit erdos1011PriceN41FreshS8L5Bad erdos1011PriceN41FreshS8L5Range199Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L5Range199 {R J : Nat}
    (hR : 199 ≤ R ∧ R < 201) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L5Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L5Range199Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L5Range199Keys erdos1011PriceN41FreshS8L5Range199Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L5Range199

end ProofLab.Erdos1011N41

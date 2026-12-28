import ProofLab.Erdos1011PriceN41FreshS8L7Base

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Range62Domain : List Nat := (erdos1011CapUniverse 8 7 4).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceN41FreshS8L7Range62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 6, 4, 30⟩,
  ⟨62, 4, 6, 6, 30⟩,
  ⟨62, 8, 6, 6, 30⟩,
  ⟨62, 10, 4, 6, 48⟩,
  ⟨62, 16, 6, 6, 30⟩,
  ⟨62, 18, 4, 6, 48⟩,
  ⟨62, 20, 4, 6, 48⟩,
  ⟨62, 32, 6, 4, 30⟩,
  ⟨62, 34, 4, 6, 48⟩,
  ⟨62, 36, 4, 6, 48⟩,
  ⟨62, 40, 4, 6, 48⟩,
  ⟨62, 42, 4, 6, 56⟩,
  ⟨63, 1, 4, 2, 32⟩,
  ⟨63, 2, 4, 4, 32⟩,
  ⟨63, 4, 4, 4, 32⟩,
  ⟨63, 5, 4, 4, 50⟩,
  ⟨63, 8, 4, 4, 32⟩,
  ⟨63, 9, 4, 4, 50⟩,
  ⟨63, 10, 4, 6, 50⟩,
  ⟨63, 16, 4, 4, 32⟩,
  ⟨63, 17, 4, 4, 50⟩,
  ⟨63, 18, 3, 6, 50⟩,
  ⟨63, 20, 4, 6, 50⟩,
  ⟨63, 21, 3, 6, 62⟩,
  ⟨63, 32, 4, 2, 32⟩,
  ⟨63, 33, 4, 4, 50⟩,
  ⟨63, 34, 4, 4, 50⟩,
  ⟨63, 36, 4, 4, 50⟩,
  ⟨63, 37, 4, 6, 62⟩,
  ⟨63, 40, 4, 4, 50⟩,
  ⟨63, 41, 4, 6, 62⟩,
  ⟨63, 42, 3, 6, 62⟩,
  ⟨64, 64, 0, 8, 8⟩,
  ⟨65, 1, 8, 8, 16⟩,
  ⟨65, 64, 8, 8, 16⟩,
  ⟨66, 2, 6, 6, 16⟩,
  ⟨66, 64, 6, 6, 16⟩,
  ⟨66, 66, 0, 8, 16⟩]

theorem erdos1011PriceN41FreshS8L7Range62Keys : erdos1011PriceN41FreshS8L7Range62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceN41FreshS8L7Range62Domain 62 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceN41FreshS8L7Range62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 7 4) erdos1011PriceN41FreshS8L7Limit erdos1011PriceN41FreshS8L7Bad erdos1011PriceN41FreshS8L7Range62Table = true := by
  decide +kernel

theorem erdos1011PriceN41FreshS8L7Range62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 67) (hJ : J ∈ erdos1011CapUniverse 8 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceN41FreshS8L7Limit R ∨ (R,J) ∈ erdos1011PriceN41FreshS8L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceN41FreshS8L7Range62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceN41FreshS8L7Range62Keys erdos1011PriceN41FreshS8L7Range62Check hR hJdom hsub

#print axioms erdos1011PriceN41FreshS8L7Range62

end ProofLab.Erdos1011N41

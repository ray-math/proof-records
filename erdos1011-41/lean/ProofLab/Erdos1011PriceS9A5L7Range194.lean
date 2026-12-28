import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range194Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range194Table : List Erdos1011PriceWitness := [
  ⟨194, 2, 10, 6, 28⟩,
  ⟨194, 64, 10, 6, 28⟩,
  ⟨194, 66, 10, 8, 36⟩,
  ⟨194, 128, 6, 10, 26⟩,
  ⟨194, 130, 6, 10, 34⟩,
  ⟨194, 192, 6, 10, 34⟩,
  ⟨194, 194, 0, 10, 30⟩,
  ⟨195, 1, 8, 8, 32⟩,
  ⟨195, 2, 8, 6, 32⟩,
  ⟨195, 64, 8, 6, 32⟩,
  ⟨195, 66, 8, 8, 48⟩,
  ⟨195, 128, 8, 8, 32⟩,
  ⟨195, 129, 6, 10, 48⟩,
  ⟨195, 130, 6, 8, 50⟩,
  ⟨195, 192, 6, 8, 50⟩,
  ⟨195, 194, 6, 10, 54⟩,
  ⟨196, 4, 8, 8, 28⟩,
  ⟨196, 64, 8, 8, 28⟩,
  ⟨196, 68, 8, 8, 36⟩,
  ⟨196, 128, 8, 10, 26⟩,
  ⟨196, 132, 6, 10, 36⟩,
  ⟨196, 192, 6, 10, 36⟩,
  ⟨196, 196, 0, 10, 30⟩,
  ⟨197, 1, 8, 6, 34⟩,
  ⟨197, 4, 8, 6, 32⟩,
  ⟨197, 5, 8, 8, 50⟩,
  ⟨197, 64, 8, 8, 34⟩,
  ⟨197, 68, 8, 8, 50⟩,
  ⟨197, 128, 6, 8, 34⟩,
  ⟨197, 129, 6, 8, 48⟩,
  ⟨197, 132, 6, 8, 48⟩,
  ⟨197, 133, 6, 10, 52⟩,
  ⟨197, 192, 6, 10, 46⟩,
  ⟨197, 196, 6, 10, 50⟩,
  ⟨198, 2, 8, 6, 34⟩,
  ⟨198, 4, 8, 8, 34⟩,
  ⟨198, 64, 8, 6, 32⟩,
  ⟨198, 66, 8, 8, 50⟩,
  ⟨198, 68, 8, 8, 50⟩,
  ⟨198, 128, 6, 8, 34⟩,
  ⟨198, 130, 6, 8, 48⟩,
  ⟨198, 132, 6, 10, 46⟩,
  ⟨198, 192, 6, 8, 48⟩,
  ⟨198, 194, 6, 10, 52⟩,
  ⟨198, 196, 6, 10, 50⟩,
  ⟨199, 1, 6, 6, 36⟩,
  ⟨199, 2, 6, 6, 36⟩,
  ⟨199, 4, 6, 6, 36⟩,
  ⟨199, 5, 6, 8, 56⟩,
  ⟨199, 64, 6, 6, 36⟩,
  ⟨199, 66, 6, 8, 56⟩,
  ⟨199, 68, 6, 6, 56⟩,
  ⟨199, 128, 6, 6, 36⟩,
  ⟨199, 129, 6, 8, 56⟩,
  ⟨199, 130, 6, 8, 56⟩,
  ⟨199, 132, 6, 8, 56⟩,
  ⟨199, 133, 6, 8, 68⟩,
  ⟨199, 192, 6, 8, 56⟩,
  ⟨199, 194, 6, 8, 68⟩,
  ⟨199, 196, 6, 8, 66⟩,
  ⟨200, 8, 8, 8, 28⟩,
  ⟨200, 64, 8, 8, 28⟩,
  ⟨200, 72, 8, 8, 36⟩,
  ⟨200, 128, 8, 10, 26⟩,
  ⟨200, 136, 6, 10, 36⟩,
  ⟨200, 192, 6, 10, 36⟩,
  ⟨200, 200, 0, 10, 30⟩,
  ⟨201, 1, 8, 8, 32⟩,
  ⟨201, 8, 8, 6, 32⟩,
  ⟨201, 9, 8, 8, 48⟩,
  ⟨201, 64, 8, 8, 32⟩,
  ⟨201, 72, 8, 8, 48⟩,
  ⟨201, 128, 8, 8, 32⟩,
  ⟨201, 129, 6, 8, 50⟩,
  ⟨201, 136, 6, 8, 50⟩,
  ⟨201, 137, 6, 10, 52⟩,
  ⟨201, 192, 6, 8, 50⟩,
  ⟨201, 200, 6, 10, 52⟩]

theorem erdos1011PriceS9A5L7Range194Keys : erdos1011PriceS9A5L7Range194Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range194Domain 194 8 := by decide +kernel

theorem erdos1011PriceS9A5L7Range194Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range194Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range194 {R J : Nat}
    (hR : 194 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range194Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range194Keys erdos1011PriceS9A5L7Range194Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range194

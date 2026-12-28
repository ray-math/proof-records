import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range194Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range194Table : List Erdos1011PriceWitness := [
  ⟨194, 2, 8, 6, 24⟩,
  ⟨194, 64, 8, 6, 24⟩,
  ⟨194, 66, 8, 8, 32⟩,
  ⟨194, 128, 6, 8, 24⟩,
  ⟨194, 130, 6, 8, 30⟩,
  ⟨194, 192, 6, 8, 30⟩,
  ⟨194, 194, 0, 8, 24⟩,
  ⟨195, 1, 8, 8, 32⟩,
  ⟨195, 2, 8, 6, 32⟩,
  ⟨195, 64, 8, 6, 32⟩,
  ⟨195, 66, 8, 8, 48⟩,
  ⟨195, 128, 8, 8, 32⟩,
  ⟨195, 129, 6, 8, 44⟩,
  ⟨195, 130, 6, 8, 48⟩,
  ⟨195, 192, 6, 8, 48⟩,
  ⟨195, 194, 6, 8, 48⟩,
  ⟨196, 4, 8, 8, 24⟩,
  ⟨196, 64, 8, 8, 24⟩,
  ⟨196, 68, 8, 8, 32⟩,
  ⟨196, 128, 8, 8, 24⟩,
  ⟨196, 132, 6, 8, 32⟩,
  ⟨196, 192, 6, 8, 32⟩,
  ⟨196, 196, 0, 8, 24⟩,
  ⟨197, 1, 8, 6, 32⟩,
  ⟨197, 4, 8, 6, 30⟩,
  ⟨197, 5, 8, 8, 48⟩,
  ⟨197, 64, 8, 8, 32⟩,
  ⟨197, 68, 8, 8, 48⟩,
  ⟨197, 128, 6, 8, 32⟩,
  ⟨197, 129, 6, 8, 44⟩,
  ⟨197, 132, 6, 8, 46⟩,
  ⟨197, 133, 6, 8, 46⟩,
  ⟨197, 192, 6, 8, 42⟩,
  ⟨197, 196, 6, 8, 44⟩,
  ⟨198, 2, 8, 6, 32⟩,
  ⟨198, 4, 8, 8, 32⟩,
  ⟨198, 64, 8, 6, 30⟩,
  ⟨198, 66, 8, 8, 48⟩,
  ⟨198, 68, 8, 8, 48⟩,
  ⟨198, 128, 6, 8, 32⟩,
  ⟨198, 130, 6, 8, 44⟩,
  ⟨198, 132, 6, 8, 42⟩,
  ⟨198, 192, 6, 8, 46⟩,
  ⟨198, 194, 6, 8, 46⟩,
  ⟨198, 196, 6, 8, 44⟩,
  ⟨199, 1, 6, 6, 36⟩,
  ⟨199, 2, 6, 6, 36⟩,
  ⟨199, 4, 6, 6, 36⟩,
  ⟨199, 5, 6, 8, 56⟩,
  ⟨199, 64, 6, 6, 36⟩,
  ⟨199, 66, 6, 8, 56⟩,
  ⟨199, 68, 6, 6, 56⟩,
  ⟨199, 128, 6, 6, 36⟩,
  ⟨199, 129, 6, 8, 54⟩,
  ⟨199, 130, 6, 8, 54⟩,
  ⟨199, 132, 6, 8, 56⟩,
  ⟨199, 133, 6, 8, 62⟩,
  ⟨199, 192, 6, 8, 56⟩,
  ⟨199, 194, 6, 8, 62⟩,
  ⟨199, 196, 6, 8, 64⟩,
  ⟨200, 8, 8, 8, 24⟩,
  ⟨200, 64, 8, 8, 24⟩,
  ⟨200, 72, 8, 8, 32⟩,
  ⟨200, 128, 8, 8, 24⟩,
  ⟨200, 136, 6, 8, 32⟩,
  ⟨200, 192, 6, 8, 32⟩,
  ⟨200, 200, 0, 8, 24⟩,
  ⟨201, 1, 8, 8, 32⟩,
  ⟨201, 8, 8, 6, 32⟩,
  ⟨201, 9, 8, 8, 48⟩,
  ⟨201, 64, 8, 8, 32⟩,
  ⟨201, 72, 8, 8, 48⟩,
  ⟨201, 128, 8, 8, 32⟩,
  ⟨201, 129, 6, 8, 46⟩,
  ⟨201, 136, 6, 8, 48⟩,
  ⟨201, 137, 6, 8, 46⟩,
  ⟨201, 192, 6, 8, 46⟩,
  ⟨201, 200, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L7Range194Keys : erdos1011PriceS9A4L7Range194Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range194Domain 194 8 := by decide +kernel

theorem erdos1011PriceS9A4L7Range194Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range194Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range194 {R J : Nat}
    (hR : 194 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range194Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range194Keys erdos1011PriceS9A4L7Range194Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range194

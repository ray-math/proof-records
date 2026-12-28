import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range197Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range197Table : List Erdos1011PriceWitness := [
  ⟨197, 1, 8, 8, 32⟩,
  ⟨197, 4, 8, 8, 32⟩,
  ⟨197, 5, 8, 8, 48⟩,
  ⟨197, 64, 8, 8, 32⟩,
  ⟨197, 65, 8, 8, 48⟩,
  ⟨197, 68, 8, 8, 48⟩,
  ⟨197, 69, 8, 8, 48⟩,
  ⟨197, 128, 8, 8, 32⟩,
  ⟨197, 129, 8, 8, 48⟩,
  ⟨197, 132, 8, 8, 48⟩,
  ⟨197, 133, 8, 8, 48⟩,
  ⟨197, 192, 8, 8, 48⟩,
  ⟨197, 193, 8, 8, 48⟩,
  ⟨197, 196, 8, 8, 48⟩,
  ⟨197, 197, 0, 8, 32⟩,
  ⟨198, 2, 8, 8, 32⟩,
  ⟨198, 4, 8, 8, 32⟩,
  ⟨198, 64, 8, 8, 32⟩,
  ⟨198, 66, 8, 8, 48⟩,
  ⟨198, 68, 8, 8, 48⟩,
  ⟨198, 128, 8, 8, 32⟩,
  ⟨198, 130, 8, 8, 48⟩,
  ⟨198, 132, 8, 8, 48⟩,
  ⟨198, 192, 8, 8, 48⟩,
  ⟨198, 194, 8, 8, 48⟩,
  ⟨198, 196, 8, 8, 48⟩,
  ⟨199, 1, 8, 8, 40⟩,
  ⟨199, 2, 8, 8, 40⟩,
  ⟨199, 4, 8, 8, 40⟩,
  ⟨199, 5, 8, 8, 64⟩,
  ⟨199, 64, 8, 8, 40⟩,
  ⟨199, 65, 8, 8, 64⟩,
  ⟨199, 66, 8, 8, 64⟩,
  ⟨199, 68, 8, 8, 64⟩,
  ⟨199, 69, 8, 8, 72⟩,
  ⟨199, 128, 8, 8, 40⟩,
  ⟨199, 129, 8, 8, 64⟩,
  ⟨199, 130, 8, 8, 64⟩,
  ⟨199, 132, 8, 8, 64⟩,
  ⟨199, 133, 8, 8, 72⟩,
  ⟨199, 192, 8, 8, 64⟩,
  ⟨199, 193, 8, 8, 72⟩,
  ⟨199, 194, 8, 8, 72⟩,
  ⟨199, 196, 8, 8, 72⟩,
  ⟨199, 197, 8, 8, 64⟩,
  ⟨200, 8, 8, 8, 24⟩,
  ⟨200, 64, 8, 8, 24⟩,
  ⟨200, 72, 8, 8, 32⟩,
  ⟨200, 128, 8, 8, 24⟩,
  ⟨200, 136, 8, 8, 32⟩,
  ⟨200, 192, 8, 8, 32⟩,
  ⟨200, 200, 0, 8, 24⟩,
  ⟨201, 1, 8, 8, 32⟩,
  ⟨201, 8, 8, 8, 32⟩,
  ⟨201, 9, 8, 8, 48⟩,
  ⟨201, 64, 8, 8, 32⟩,
  ⟨201, 65, 8, 8, 48⟩,
  ⟨201, 72, 8, 8, 48⟩,
  ⟨201, 73, 8, 8, 48⟩,
  ⟨201, 128, 8, 8, 32⟩,
  ⟨201, 129, 8, 8, 48⟩,
  ⟨201, 136, 8, 8, 48⟩,
  ⟨201, 137, 8, 8, 48⟩,
  ⟨201, 192, 8, 8, 48⟩,
  ⟨201, 193, 8, 8, 48⟩,
  ⟨201, 200, 8, 8, 48⟩,
  ⟨201, 201, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range197Keys : erdos1011PriceS10A4L5Range197Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range197Domain 197 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range197Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range197Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range197 {R J : Nat}
    (hR : 197 ≤ R ∧ R < 202) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range197Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range197Keys erdos1011PriceS10A4L5Range197Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range197

import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range198Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range198Table : List Erdos1011PriceWitness := [
  ⟨198, 2, 8, 8, 32⟩,
  ⟨198, 4, 8, 8, 32⟩,
  ⟨198, 64, 8, 8, 32⟩,
  ⟨198, 66, 8, 8, 48⟩,
  ⟨198, 68, 8, 8, 48⟩,
  ⟨198, 128, 8, 8, 32⟩,
  ⟨198, 130, 8, 8, 48⟩,
  ⟨198, 132, 8, 8, 48⟩,
  ⟨199, 1, 8, 6, 40⟩,
  ⟨199, 2, 8, 8, 40⟩,
  ⟨199, 4, 8, 8, 40⟩,
  ⟨199, 5, 8, 8, 64⟩,
  ⟨199, 64, 8, 8, 40⟩,
  ⟨199, 65, 8, 8, 64⟩,
  ⟨199, 66, 6, 8, 60⟩,
  ⟨199, 68, 8, 8, 64⟩,
  ⟨199, 69, 6, 8, 72⟩,
  ⟨199, 128, 8, 6, 40⟩,
  ⟨199, 129, 8, 8, 64⟩,
  ⟨199, 130, 6, 8, 62⟩,
  ⟨199, 132, 8, 8, 64⟩,
  ⟨199, 133, 8, 8, 72⟩,
  ⟨200, 8, 8, 8, 24⟩,
  ⟨200, 64, 8, 8, 24⟩,
  ⟨200, 72, 8, 8, 32⟩,
  ⟨200, 128, 8, 8, 24⟩,
  ⟨200, 136, 8, 8, 32⟩,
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
  ⟨202, 2, 8, 8, 32⟩,
  ⟨202, 8, 8, 8, 32⟩,
  ⟨202, 10, 8, 8, 48⟩,
  ⟨202, 64, 8, 8, 32⟩,
  ⟨202, 66, 8, 8, 48⟩,
  ⟨202, 72, 8, 8, 48⟩,
  ⟨202, 74, 8, 8, 48⟩,
  ⟨202, 128, 8, 8, 32⟩,
  ⟨202, 130, 8, 8, 48⟩,
  ⟨202, 136, 8, 8, 48⟩,
  ⟨202, 138, 8, 8, 48⟩,
  ⟨203, 1, 8, 8, 40⟩,
  ⟨203, 2, 8, 8, 40⟩,
  ⟨203, 8, 8, 6, 40⟩,
  ⟨203, 9, 8, 8, 64⟩,
  ⟨203, 10, 8, 8, 64⟩,
  ⟨203, 64, 8, 8, 40⟩,
  ⟨203, 65, 6, 8, 62⟩,
  ⟨203, 66, 6, 8, 62⟩,
  ⟨203, 72, 6, 8, 64⟩,
  ⟨203, 73, 6, 8, 68⟩,
  ⟨203, 74, 6, 8, 68⟩,
  ⟨203, 128, 8, 8, 40⟩,
  ⟨203, 129, 8, 8, 64⟩,
  ⟨203, 130, 8, 8, 64⟩,
  ⟨203, 136, 8, 8, 64⟩,
  ⟨203, 137, 6, 8, 72⟩,
  ⟨203, 138, 6, 8, 72⟩,
  ⟨204, 4, 8, 8, 32⟩,
  ⟨204, 8, 8, 8, 32⟩,
  ⟨204, 64, 8, 8, 32⟩,
  ⟨204, 68, 8, 8, 48⟩,
  ⟨204, 72, 8, 8, 48⟩,
  ⟨204, 128, 8, 8, 32⟩,
  ⟨204, 132, 8, 8, 48⟩,
  ⟨204, 136, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range198Keys : erdos1011PriceS10A4L9Range198Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range198Domain 198 7 := by decide +kernel

theorem erdos1011PriceS10A4L9Range198Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range198Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range198 {R J : Nat}
    (hR : 198 ≤ R ∧ R < 205) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range198Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range198Keys erdos1011PriceS10A4L9Range198Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range198

import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range223Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range223Table : List Erdos1011PriceWitness := [
  ⟨223, 1, 6, 6, 52⟩,
  ⟨223, 2, 6, 6, 52⟩,
  ⟨223, 4, 6, 6, 52⟩,
  ⟨223, 5, 6, 8, 82⟩,
  ⟨223, 8, 6, 6, 52⟩,
  ⟨223, 9, 6, 8, 82⟩,
  ⟨223, 10, 6, 8, 82⟩,
  ⟨223, 16, 6, 4, 52⟩,
  ⟨223, 17, 6, 6, 84⟩,
  ⟨223, 18, 6, 6, 84⟩,
  ⟨223, 20, 6, 6, 84⟩,
  ⟨223, 21, 6, 8, 102⟩,
  ⟨223, 64, 6, 4, 52⟩,
  ⟨223, 66, 6, 6, 84⟩,
  ⟨223, 68, 6, 6, 84⟩,
  ⟨223, 72, 6, 6, 84⟩,
  ⟨223, 74, 6, 8, 102⟩,
  ⟨223, 80, 6, 6, 84⟩,
  ⟨223, 82, 6, 8, 104⟩,
  ⟨223, 84, 6, 8, 104⟩,
  ⟨223, 128, 6, 6, 52⟩,
  ⟨223, 129, 6, 8, 82⟩,
  ⟨223, 130, 6, 8, 82⟩,
  ⟨223, 132, 6, 8, 82⟩,
  ⟨223, 133, 4, 8, 96⟩,
  ⟨223, 136, 6, 8, 82⟩,
  ⟨223, 137, 4, 8, 96⟩,
  ⟨223, 138, 4, 8, 96⟩,
  ⟨223, 144, 6, 6, 84⟩,
  ⟨223, 145, 6, 8, 102⟩,
  ⟨223, 146, 6, 8, 102⟩,
  ⟨223, 148, 6, 8, 102⟩,
  ⟨223, 149, 4, 8, 102⟩,
  ⟨223, 192, 6, 6, 84⟩,
  ⟨223, 194, 6, 8, 102⟩,
  ⟨223, 196, 6, 8, 102⟩,
  ⟨223, 200, 6, 8, 102⟩,
  ⟨223, 202, 4, 8, 102⟩,
  ⟨223, 208, 6, 8, 104⟩,
  ⟨223, 210, 4, 8, 110⟩,
  ⟨223, 212, 4, 8, 110⟩,
  ⟨224, 32, 8, 8, 24⟩,
  ⟨224, 64, 8, 8, 24⟩,
  ⟨224, 128, 8, 8, 24⟩,
  ⟨224, 160, 8, 8, 32⟩,
  ⟨224, 192, 8, 8, 32⟩,
  ⟨225, 1, 8, 8, 32⟩,
  ⟨225, 32, 8, 8, 32⟩,
  ⟨225, 33, 8, 8, 48⟩,
  ⟨225, 64, 8, 8, 32⟩,
  ⟨225, 128, 8, 8, 32⟩,
  ⟨225, 129, 8, 8, 48⟩,
  ⟨225, 160, 8, 8, 48⟩,
  ⟨225, 161, 8, 8, 48⟩,
  ⟨225, 192, 8, 8, 48⟩,
  ⟨226, 2, 8, 8, 32⟩,
  ⟨226, 32, 8, 8, 32⟩,
  ⟨226, 34, 8, 8, 48⟩,
  ⟨226, 64, 8, 8, 32⟩,
  ⟨226, 66, 8, 8, 48⟩,
  ⟨226, 128, 8, 8, 32⟩,
  ⟨226, 130, 8, 8, 48⟩,
  ⟨226, 160, 8, 8, 48⟩,
  ⟨226, 162, 8, 8, 48⟩,
  ⟨226, 192, 8, 8, 48⟩,
  ⟨226, 194, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range223Keys : erdos1011PriceS10A4L7Range223Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range223Domain 223 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range223Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range223Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range223 {R J : Nat}
    (hR : 223 ≤ R ∧ R < 227) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range223Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range223Keys erdos1011PriceS10A4L7Range223Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range223

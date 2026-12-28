import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range170Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range170Table : List Erdos1011PriceWitness := [
  ⟨170, 2, 8, 8, 32⟩,
  ⟨170, 8, 8, 8, 32⟩,
  ⟨170, 10, 8, 8, 48⟩,
  ⟨170, 32, 8, 8, 32⟩,
  ⟨170, 34, 8, 8, 48⟩,
  ⟨170, 40, 8, 8, 48⟩,
  ⟨170, 42, 8, 8, 48⟩,
  ⟨170, 128, 8, 8, 32⟩,
  ⟨170, 130, 8, 8, 48⟩,
  ⟨170, 136, 8, 8, 48⟩,
  ⟨170, 138, 8, 8, 48⟩,
  ⟨170, 160, 8, 8, 48⟩,
  ⟨170, 162, 6, 8, 46⟩,
  ⟨170, 168, 8, 8, 48⟩,
  ⟨170, 170, 0, 8, 32⟩,
  ⟨171, 1, 8, 8, 40⟩,
  ⟨171, 2, 8, 8, 40⟩,
  ⟨171, 8, 8, 6, 40⟩,
  ⟨171, 9, 8, 8, 64⟩,
  ⟨171, 10, 8, 8, 64⟩,
  ⟨171, 32, 8, 6, 40⟩,
  ⟨171, 33, 8, 8, 64⟩,
  ⟨171, 34, 8, 8, 64⟩,
  ⟨171, 40, 8, 8, 64⟩,
  ⟨171, 41, 8, 8, 72⟩,
  ⟨171, 42, 8, 8, 72⟩,
  ⟨171, 128, 8, 8, 40⟩,
  ⟨171, 129, 6, 8, 64⟩,
  ⟨171, 130, 6, 8, 64⟩,
  ⟨171, 136, 8, 8, 64⟩,
  ⟨171, 137, 6, 8, 70⟩,
  ⟨171, 138, 6, 8, 70⟩,
  ⟨171, 160, 8, 8, 64⟩,
  ⟨171, 161, 6, 8, 70⟩,
  ⟨171, 162, 6, 8, 70⟩,
  ⟨171, 168, 8, 8, 72⟩,
  ⟨171, 169, 6, 8, 64⟩,
  ⟨171, 170, 6, 8, 64⟩,
  ⟨172, 4, 8, 8, 32⟩,
  ⟨172, 8, 8, 8, 32⟩,
  ⟨172, 32, 8, 8, 32⟩,
  ⟨172, 36, 8, 8, 48⟩,
  ⟨172, 40, 8, 8, 48⟩,
  ⟨172, 128, 8, 8, 32⟩,
  ⟨172, 132, 8, 8, 48⟩,
  ⟨172, 136, 8, 8, 48⟩,
  ⟨172, 160, 8, 8, 48⟩,
  ⟨172, 164, 8, 8, 48⟩,
  ⟨172, 168, 8, 8, 48⟩,
  ⟨173, 1, 8, 6, 40⟩,
  ⟨173, 4, 8, 8, 40⟩,
  ⟨173, 5, 8, 8, 64⟩,
  ⟨173, 8, 8, 8, 40⟩,
  ⟨173, 9, 8, 8, 64⟩,
  ⟨173, 32, 8, 6, 40⟩,
  ⟨173, 33, 8, 8, 64⟩,
  ⟨173, 36, 8, 8, 64⟩,
  ⟨173, 37, 8, 8, 72⟩,
  ⟨173, 40, 8, 8, 64⟩,
  ⟨173, 41, 8, 8, 72⟩,
  ⟨173, 128, 8, 8, 40⟩,
  ⟨173, 129, 8, 8, 64⟩,
  ⟨173, 132, 6, 8, 64⟩,
  ⟨173, 133, 6, 8, 70⟩,
  ⟨173, 136, 6, 8, 64⟩,
  ⟨173, 137, 6, 8, 70⟩,
  ⟨173, 160, 8, 8, 64⟩,
  ⟨173, 161, 8, 8, 72⟩,
  ⟨173, 164, 6, 8, 70⟩,
  ⟨173, 165, 6, 8, 64⟩,
  ⟨173, 168, 6, 8, 70⟩,
  ⟨173, 169, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range170Keys : erdos1011PriceS10A4L7Range170Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range170Domain 170 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range170Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range170Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range170 {R J : Nat}
    (hR : 170 ≤ R ∧ R < 174) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range170Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range170Keys erdos1011PriceS10A4L7Range170Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range170

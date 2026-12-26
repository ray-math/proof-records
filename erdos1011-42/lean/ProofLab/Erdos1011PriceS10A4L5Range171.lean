import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range171Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range171Table : List Erdos1011PriceWitness := [
  ⟨171, 1, 8, 8, 40⟩,
  ⟨171, 2, 8, 8, 40⟩,
  ⟨171, 8, 8, 6, 40⟩,
  ⟨171, 9, 8, 8, 64⟩,
  ⟨171, 10, 8, 8, 64⟩,
  ⟨171, 32, 8, 8, 40⟩,
  ⟨171, 33, 8, 8, 64⟩,
  ⟨171, 34, 8, 8, 64⟩,
  ⟨171, 40, 8, 8, 64⟩,
  ⟨171, 41, 8, 8, 72⟩,
  ⟨171, 42, 8, 8, 72⟩,
  ⟨171, 128, 8, 8, 40⟩,
  ⟨171, 129, 8, 8, 64⟩,
  ⟨171, 130, 8, 8, 64⟩,
  ⟨171, 136, 8, 8, 64⟩,
  ⟨171, 137, 8, 8, 72⟩,
  ⟨171, 138, 8, 8, 72⟩,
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
  ⟨173, 32, 8, 8, 40⟩,
  ⟨173, 33, 8, 8, 64⟩,
  ⟨173, 36, 8, 8, 64⟩,
  ⟨173, 37, 8, 8, 72⟩,
  ⟨173, 40, 8, 8, 64⟩,
  ⟨173, 41, 8, 8, 72⟩,
  ⟨173, 128, 8, 8, 40⟩,
  ⟨173, 129, 8, 8, 64⟩,
  ⟨173, 132, 8, 8, 64⟩,
  ⟨173, 133, 8, 8, 72⟩,
  ⟨173, 136, 8, 8, 64⟩,
  ⟨173, 137, 8, 8, 72⟩,
  ⟨173, 160, 8, 8, 64⟩,
  ⟨173, 161, 8, 8, 72⟩,
  ⟨173, 164, 6, 8, 70⟩,
  ⟨173, 165, 6, 8, 64⟩,
  ⟨173, 168, 6, 8, 70⟩,
  ⟨173, 169, 6, 8, 64⟩,
  ⟨174, 2, 8, 8, 40⟩,
  ⟨174, 4, 8, 8, 40⟩,
  ⟨174, 8, 8, 8, 40⟩,
  ⟨174, 10, 8, 8, 64⟩,
  ⟨174, 32, 8, 8, 40⟩,
  ⟨174, 34, 8, 8, 64⟩,
  ⟨174, 36, 8, 8, 64⟩,
  ⟨174, 40, 8, 8, 64⟩,
  ⟨174, 42, 8, 8, 72⟩,
  ⟨174, 128, 8, 8, 40⟩,
  ⟨174, 130, 8, 8, 64⟩,
  ⟨174, 132, 8, 8, 64⟩,
  ⟨174, 136, 8, 8, 64⟩,
  ⟨174, 138, 8, 8, 72⟩,
  ⟨174, 160, 8, 8, 64⟩,
  ⟨174, 162, 8, 8, 72⟩,
  ⟨174, 164, 8, 8, 72⟩,
  ⟨174, 168, 8, 8, 72⟩,
  ⟨174, 170, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range171Keys : erdos1011PriceS10A4L5Range171Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range171Domain 171 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range171Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range171Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range171 {R J : Nat}
    (hR : 171 ≤ R ∧ R < 175) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range171Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range171Keys erdos1011PriceS10A4L5Range171Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range171

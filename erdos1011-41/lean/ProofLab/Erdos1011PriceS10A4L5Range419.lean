import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range419Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range419Table : List Erdos1011PriceWitness := [
  ⟨419, 1, 8, 8, 40⟩,
  ⟨419, 2, 8, 8, 40⟩,
  ⟨419, 32, 8, 8, 40⟩,
  ⟨419, 33, 8, 8, 64⟩,
  ⟨419, 34, 8, 8, 64⟩,
  ⟨419, 128, 8, 8, 40⟩,
  ⟨419, 129, 8, 8, 64⟩,
  ⟨419, 130, 8, 8, 64⟩,
  ⟨419, 160, 8, 8, 64⟩,
  ⟨419, 161, 8, 8, 72⟩,
  ⟨419, 162, 8, 8, 72⟩,
  ⟨419, 256, 8, 8, 40⟩,
  ⟨419, 257, 8, 8, 64⟩,
  ⟨419, 258, 8, 8, 64⟩,
  ⟨419, 288, 8, 8, 64⟩,
  ⟨419, 289, 8, 8, 72⟩,
  ⟨419, 290, 8, 8, 72⟩,
  ⟨419, 384, 8, 8, 64⟩,
  ⟨419, 385, 8, 8, 72⟩,
  ⟨419, 386, 8, 8, 72⟩,
  ⟨419, 416, 6, 8, 68⟩,
  ⟨419, 417, 6, 8, 60⟩,
  ⟨419, 418, 6, 8, 60⟩,
  ⟨420, 4, 8, 8, 32⟩,
  ⟨420, 32, 8, 8, 32⟩,
  ⟨420, 36, 8, 8, 48⟩,
  ⟨420, 128, 8, 8, 32⟩,
  ⟨420, 132, 8, 8, 48⟩,
  ⟨420, 160, 8, 8, 48⟩,
  ⟨420, 164, 8, 8, 48⟩,
  ⟨420, 256, 8, 8, 32⟩,
  ⟨420, 260, 8, 8, 48⟩,
  ⟨420, 288, 8, 8, 48⟩,
  ⟨420, 292, 8, 8, 48⟩,
  ⟨420, 384, 8, 8, 48⟩,
  ⟨420, 388, 8, 8, 48⟩,
  ⟨420, 416, 6, 8, 46⟩,
  ⟨420, 420, 0, 8, 32⟩,
  ⟨421, 1, 8, 6, 40⟩,
  ⟨421, 4, 8, 6, 40⟩,
  ⟨421, 5, 8, 8, 64⟩,
  ⟨421, 32, 8, 8, 40⟩,
  ⟨421, 33, 8, 8, 64⟩,
  ⟨421, 36, 8, 8, 64⟩,
  ⟨421, 37, 8, 8, 72⟩,
  ⟨421, 128, 8, 8, 40⟩,
  ⟨421, 129, 8, 8, 64⟩,
  ⟨421, 132, 8, 8, 64⟩,
  ⟨421, 133, 8, 8, 72⟩,
  ⟨421, 160, 8, 8, 64⟩,
  ⟨421, 161, 8, 8, 72⟩,
  ⟨421, 164, 8, 8, 72⟩,
  ⟨421, 165, 8, 8, 64⟩,
  ⟨421, 256, 8, 8, 40⟩,
  ⟨421, 257, 8, 8, 64⟩,
  ⟨421, 260, 8, 8, 64⟩,
  ⟨421, 261, 8, 8, 72⟩,
  ⟨421, 288, 8, 8, 64⟩,
  ⟨421, 289, 8, 8, 72⟩,
  ⟨421, 292, 8, 8, 72⟩,
  ⟨421, 293, 8, 8, 64⟩,
  ⟨421, 384, 8, 8, 64⟩,
  ⟨421, 385, 8, 8, 72⟩,
  ⟨421, 388, 8, 8, 72⟩,
  ⟨421, 389, 8, 8, 64⟩,
  ⟨421, 416, 6, 8, 64⟩,
  ⟨421, 417, 4, 8, 58⟩,
  ⟨421, 420, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range419Keys : erdos1011PriceS10A4L5Range419Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range419Domain 419 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range419Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range419Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range419 {R J : Nat}
    (hR : 419 ≤ R ∧ R < 422) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range419Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range419Keys erdos1011PriceS10A4L5Range419Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range419

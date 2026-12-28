import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range418Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range418Table : List Erdos1011PriceWitness := [
  ⟨418, 2, 8, 8, 32⟩,
  ⟨418, 32, 8, 8, 32⟩,
  ⟨418, 34, 8, 8, 48⟩,
  ⟨418, 128, 8, 8, 32⟩,
  ⟨418, 130, 8, 8, 48⟩,
  ⟨418, 160, 8, 8, 48⟩,
  ⟨418, 162, 8, 8, 48⟩,
  ⟨418, 256, 8, 8, 32⟩,
  ⟨418, 258, 8, 8, 48⟩,
  ⟨418, 288, 8, 8, 48⟩,
  ⟨418, 290, 8, 8, 48⟩,
  ⟨419, 1, 8, 8, 40⟩,
  ⟨419, 2, 8, 8, 40⟩,
  ⟨419, 32, 8, 6, 38⟩,
  ⟨419, 33, 8, 8, 64⟩,
  ⟨419, 34, 8, 8, 64⟩,
  ⟨419, 128, 8, 6, 40⟩,
  ⟨419, 129, 8, 8, 64⟩,
  ⟨419, 130, 8, 8, 64⟩,
  ⟨419, 160, 8, 8, 64⟩,
  ⟨419, 161, 8, 8, 72⟩,
  ⟨419, 162, 8, 8, 72⟩,
  ⟨419, 256, 8, 8, 40⟩,
  ⟨419, 258, 6, 8, 64⟩,
  ⟨419, 288, 8, 8, 64⟩,
  ⟨419, 290, 6, 8, 72⟩,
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
  ⟨421, 1, 8, 8, 40⟩,
  ⟨421, 4, 8, 6, 40⟩,
  ⟨421, 5, 8, 8, 64⟩,
  ⟨421, 32, 8, 6, 40⟩,
  ⟨421, 33, 8, 8, 64⟩,
  ⟨421, 36, 8, 6, 64⟩,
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
  ⟨421, 260, 6, 8, 62⟩,
  ⟨421, 288, 6, 8, 62⟩,
  ⟨421, 292, 6, 8, 68⟩,
  ⟨422, 2, 8, 8, 40⟩,
  ⟨422, 4, 8, 8, 40⟩,
  ⟨422, 32, 8, 6, 40⟩,
  ⟨422, 34, 8, 8, 64⟩,
  ⟨422, 36, 6, 8, 64⟩,
  ⟨422, 128, 8, 8, 40⟩,
  ⟨422, 130, 8, 8, 64⟩,
  ⟨422, 132, 6, 8, 62⟩,
  ⟨422, 160, 8, 8, 64⟩,
  ⟨422, 162, 6, 8, 72⟩,
  ⟨422, 164, 6, 8, 68⟩,
  ⟨422, 256, 8, 8, 40⟩,
  ⟨422, 258, 8, 8, 64⟩,
  ⟨422, 260, 6, 8, 62⟩,
  ⟨422, 288, 8, 8, 64⟩,
  ⟨422, 290, 6, 8, 72⟩,
  ⟨422, 292, 6, 8, 68⟩]

theorem erdos1011PriceS10A4L9Range418Keys : erdos1011PriceS10A4L9Range418Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range418Domain 418 5 := by decide +kernel

theorem erdos1011PriceS10A4L9Range418Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range418Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range418 {R J : Nat}
    (hR : 418 ≤ R ∧ R < 423) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range418Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range418Keys erdos1011PriceS10A4L9Range418Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range418

import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range418Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range418Table : List Erdos1011PriceWitness := [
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
  ⟨418, 384, 6, 8, 48⟩,
  ⟨418, 386, 6, 8, 46⟩,
  ⟨418, 416, 6, 8, 46⟩,
  ⟨418, 418, 0, 8, 32⟩,
  ⟨419, 1, 8, 6, 40⟩,
  ⟨419, 2, 8, 8, 40⟩,
  ⟨419, 32, 8, 6, 38⟩,
  ⟨419, 33, 8, 8, 64⟩,
  ⟨419, 34, 8, 8, 64⟩,
  ⟨419, 128, 8, 8, 40⟩,
  ⟨419, 129, 8, 8, 64⟩,
  ⟨419, 130, 6, 8, 64⟩,
  ⟨419, 160, 8, 8, 64⟩,
  ⟨419, 161, 8, 8, 72⟩,
  ⟨419, 162, 6, 8, 72⟩,
  ⟨419, 256, 8, 8, 40⟩,
  ⟨419, 257, 8, 8, 64⟩,
  ⟨419, 258, 6, 8, 64⟩,
  ⟨419, 288, 8, 8, 64⟩,
  ⟨419, 289, 8, 8, 72⟩,
  ⟨419, 290, 6, 8, 72⟩,
  ⟨419, 384, 6, 8, 58⟩,
  ⟨419, 385, 6, 8, 64⟩,
  ⟨419, 386, 6, 8, 62⟩,
  ⟨419, 416, 6, 8, 66⟩,
  ⟨419, 417, 6, 8, 60⟩,
  ⟨419, 418, 6, 8, 58⟩,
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
  ⟨420, 384, 6, 8, 48⟩,
  ⟨420, 388, 6, 8, 46⟩,
  ⟨420, 416, 6, 8, 46⟩,
  ⟨420, 420, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range418Keys : erdos1011PriceS10A4L7Range418Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range418Domain 418 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range418Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range418Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range418 {R J : Nat}
    (hR : 418 ≤ R ∧ R < 421) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range418Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range418Keys erdos1011PriceS10A4L7Range418Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range418

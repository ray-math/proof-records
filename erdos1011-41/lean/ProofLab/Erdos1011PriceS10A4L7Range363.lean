import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range363Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range363Table : List Erdos1011PriceWitness := [
  ⟨363, 1, 8, 8, 48⟩,
  ⟨363, 2, 8, 6, 48⟩,
  ⟨363, 8, 8, 4, 46⟩,
  ⟨363, 9, 8, 8, 80⟩,
  ⟨363, 10, 8, 6, 80⟩,
  ⟨363, 32, 8, 6, 48⟩,
  ⟨363, 33, 8, 8, 80⟩,
  ⟨363, 34, 8, 8, 80⟩,
  ⟨363, 40, 8, 6, 80⟩,
  ⟨363, 41, 6, 8, 96⟩,
  ⟨363, 42, 8, 8, 96⟩,
  ⟨363, 64, 8, 8, 48⟩,
  ⟨363, 66, 8, 8, 80⟩,
  ⟨363, 72, 8, 8, 80⟩,
  ⟨363, 74, 6, 8, 96⟩,
  ⟨363, 256, 8, 8, 48⟩,
  ⟨363, 257, 6, 8, 76⟩,
  ⟨363, 258, 8, 8, 80⟩,
  ⟨363, 264, 8, 8, 80⟩,
  ⟨363, 265, 6, 8, 90⟩,
  ⟨363, 266, 6, 8, 96⟩,
  ⟨363, 288, 8, 8, 80⟩,
  ⟨363, 289, 6, 8, 88⟩,
  ⟨363, 290, 6, 8, 94⟩,
  ⟨363, 296, 6, 8, 96⟩,
  ⟨363, 297, 6, 8, 90⟩,
  ⟨363, 298, 6, 8, 96⟩,
  ⟨363, 320, 6, 8, 76⟩,
  ⟨363, 322, 6, 8, 88⟩,
  ⟨363, 328, 6, 8, 90⟩,
  ⟨363, 330, 6, 8, 90⟩,
  ⟨364, 4, 8, 8, 40⟩,
  ⟨364, 8, 8, 8, 40⟩,
  ⟨364, 32, 8, 8, 40⟩,
  ⟨364, 36, 8, 8, 64⟩,
  ⟨364, 40, 8, 8, 64⟩,
  ⟨364, 64, 8, 8, 40⟩,
  ⟨364, 68, 8, 8, 64⟩,
  ⟨364, 72, 8, 8, 64⟩,
  ⟨364, 256, 8, 8, 40⟩,
  ⟨364, 260, 8, 8, 64⟩,
  ⟨364, 264, 8, 8, 64⟩,
  ⟨364, 288, 8, 8, 64⟩,
  ⟨364, 292, 6, 8, 72⟩,
  ⟨364, 296, 8, 8, 72⟩,
  ⟨364, 320, 8, 8, 64⟩,
  ⟨364, 324, 6, 8, 68⟩,
  ⟨364, 328, 6, 8, 72⟩,
  ⟨365, 1, 8, 6, 48⟩,
  ⟨365, 4, 8, 6, 48⟩,
  ⟨365, 5, 8, 8, 80⟩,
  ⟨365, 8, 8, 6, 48⟩,
  ⟨365, 9, 8, 8, 80⟩,
  ⟨365, 32, 8, 6, 48⟩,
  ⟨365, 33, 8, 8, 80⟩,
  ⟨365, 36, 8, 8, 80⟩,
  ⟨365, 37, 6, 8, 96⟩,
  ⟨365, 40, 8, 8, 80⟩,
  ⟨365, 41, 6, 8, 96⟩,
  ⟨365, 64, 8, 8, 48⟩,
  ⟨365, 68, 6, 8, 78⟩,
  ⟨365, 72, 6, 8, 78⟩,
  ⟨365, 256, 8, 8, 48⟩,
  ⟨365, 257, 6, 8, 78⟩,
  ⟨365, 260, 6, 8, 78⟩,
  ⟨365, 261, 6, 8, 90⟩,
  ⟨365, 264, 6, 8, 78⟩,
  ⟨365, 265, 6, 8, 90⟩,
  ⟨365, 288, 6, 8, 78⟩,
  ⟨365, 289, 6, 8, 90⟩,
  ⟨365, 292, 6, 8, 90⟩,
  ⟨365, 293, 6, 8, 90⟩,
  ⟨365, 296, 6, 8, 90⟩,
  ⟨365, 297, 6, 8, 90⟩,
  ⟨365, 320, 6, 8, 72⟩,
  ⟨365, 324, 6, 8, 84⟩,
  ⟨365, 328, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range363Keys : erdos1011PriceS10A4L7Range363Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range363Domain 363 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range363Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range363Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range363 {R J : Nat}
    (hR : 363 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range363Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range363Keys erdos1011PriceS10A4L7Range363Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range363

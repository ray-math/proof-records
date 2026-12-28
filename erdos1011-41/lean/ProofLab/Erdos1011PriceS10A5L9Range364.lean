import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range364Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range364Table : List Erdos1011PriceWitness := [
  ⟨364, 4, 8, 8, 42⟩,
  ⟨364, 8, 8, 8, 42⟩,
  ⟨364, 32, 8, 8, 42⟩,
  ⟨364, 36, 6, 8, 66⟩,
  ⟨364, 40, 8, 8, 70⟩,
  ⟨364, 64, 8, 8, 42⟩,
  ⟨364, 68, 6, 8, 66⟩,
  ⟨364, 72, 8, 8, 66⟩,
  ⟨364, 256, 8, 6, 42⟩,
  ⟨364, 260, 6, 8, 66⟩,
  ⟨364, 264, 8, 8, 66⟩,
  ⟨364, 288, 8, 8, 66⟩,
  ⟨364, 292, 6, 8, 72⟩,
  ⟨364, 296, 8, 8, 80⟩,
  ⟨364, 320, 8, 8, 68⟩,
  ⟨364, 324, 6, 10, 74⟩,
  ⟨364, 328, 8, 8, 78⟩,
  ⟨365, 1, 6, 6, 48⟩,
  ⟨365, 4, 6, 6, 48⟩,
  ⟨365, 5, 6, 8, 74⟩,
  ⟨365, 8, 6, 6, 48⟩,
  ⟨365, 9, 6, 8, 72⟩,
  ⟨365, 32, 6, 6, 48⟩,
  ⟨365, 33, 6, 8, 72⟩,
  ⟨365, 36, 6, 8, 72⟩,
  ⟨365, 37, 6, 8, 88⟩,
  ⟨365, 40, 6, 8, 74⟩,
  ⟨365, 41, 6, 8, 88⟩,
  ⟨365, 64, 6, 6, 48⟩,
  ⟨365, 65, 6, 8, 72⟩,
  ⟨365, 68, 6, 8, 72⟩,
  ⟨365, 69, 6, 8, 88⟩,
  ⟨365, 72, 6, 8, 72⟩,
  ⟨365, 73, 6, 8, 84⟩,
  ⟨365, 256, 6, 6, 48⟩,
  ⟨365, 260, 6, 8, 72⟩,
  ⟨365, 264, 6, 8, 72⟩,
  ⟨365, 288, 6, 8, 72⟩,
  ⟨365, 292, 6, 8, 84⟩,
  ⟨365, 296, 6, 8, 88⟩,
  ⟨365, 320, 6, 8, 74⟩,
  ⟨365, 324, 6, 8, 88⟩,
  ⟨365, 328, 6, 8, 88⟩,
  ⟨366, 2, 8, 6, 50⟩,
  ⟨366, 4, 6, 8, 48⟩,
  ⟨366, 8, 8, 6, 50⟩,
  ⟨366, 10, 6, 8, 80⟩,
  ⟨366, 32, 8, 6, 50⟩,
  ⟨366, 34, 6, 8, 80⟩,
  ⟨366, 36, 6, 8, 74⟩,
  ⟨366, 40, 6, 8, 82⟩,
  ⟨366, 42, 6, 8, 96⟩,
  ⟨366, 64, 8, 6, 50⟩,
  ⟨366, 66, 6, 8, 80⟩,
  ⟨366, 68, 6, 8, 74⟩,
  ⟨366, 72, 6, 8, 80⟩,
  ⟨366, 74, 6, 8, 92⟩,
  ⟨366, 256, 8, 4, 48⟩,
  ⟨366, 258, 6, 6, 82⟩,
  ⟨366, 260, 6, 8, 74⟩,
  ⟨366, 264, 6, 6, 80⟩,
  ⟨366, 266, 6, 8, 94⟩,
  ⟨366, 288, 6, 6, 80⟩,
  ⟨366, 290, 6, 8, 94⟩,
  ⟨366, 292, 6, 8, 88⟩,
  ⟨366, 296, 6, 8, 96⟩,
  ⟨366, 298, 6, 8, 100⟩,
  ⟨366, 320, 6, 6, 82⟩,
  ⟨366, 322, 6, 8, 96⟩,
  ⟨366, 324, 6, 8, 90⟩,
  ⟨366, 328, 6, 8, 94⟩,
  ⟨366, 330, 6, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range364Keys : erdos1011PriceS10A5L9Range364Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range364Domain 364 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range364Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range364Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range364 {R J : Nat}
    (hR : 364 ≤ R ∧ R < 367) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range364Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range364Keys erdos1011PriceS10A5L9Range364Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range364

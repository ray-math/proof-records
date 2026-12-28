import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range344Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range344Table : List Erdos1011PriceWitness := [
  ⟨344, 8, 8, 8, 32⟩,
  ⟨344, 16, 8, 8, 32⟩,
  ⟨344, 64, 8, 8, 32⟩,
  ⟨344, 72, 8, 8, 48⟩,
  ⟨344, 80, 8, 8, 48⟩,
  ⟨344, 256, 8, 8, 32⟩,
  ⟨344, 264, 8, 8, 48⟩,
  ⟨344, 272, 8, 8, 48⟩,
  ⟨344, 320, 8, 8, 48⟩,
  ⟨344, 328, 8, 8, 48⟩,
  ⟨344, 336, 8, 8, 48⟩,
  ⟨345, 1, 8, 8, 40⟩,
  ⟨345, 8, 8, 8, 40⟩,
  ⟨345, 9, 8, 8, 64⟩,
  ⟨345, 16, 8, 8, 40⟩,
  ⟨345, 64, 8, 8, 40⟩,
  ⟨345, 65, 8, 8, 64⟩,
  ⟨345, 72, 8, 8, 64⟩,
  ⟨345, 73, 8, 8, 72⟩,
  ⟨345, 80, 8, 8, 64⟩,
  ⟨345, 256, 8, 8, 40⟩,
  ⟨345, 257, 8, 8, 64⟩,
  ⟨345, 264, 8, 8, 64⟩,
  ⟨345, 265, 8, 8, 72⟩,
  ⟨345, 272, 8, 8, 64⟩,
  ⟨345, 320, 8, 8, 64⟩,
  ⟨345, 321, 8, 8, 72⟩,
  ⟨345, 328, 8, 8, 72⟩,
  ⟨345, 329, 8, 8, 64⟩,
  ⟨345, 336, 8, 8, 72⟩,
  ⟨346, 2, 8, 6, 40⟩,
  ⟨346, 8, 8, 8, 40⟩,
  ⟨346, 10, 8, 8, 64⟩,
  ⟨346, 16, 8, 8, 40⟩,
  ⟨346, 18, 8, 8, 64⟩,
  ⟨346, 64, 8, 8, 40⟩,
  ⟨346, 66, 8, 8, 64⟩,
  ⟨346, 72, 8, 8, 64⟩,
  ⟨346, 74, 8, 8, 72⟩,
  ⟨346, 80, 8, 8, 64⟩,
  ⟨346, 82, 8, 8, 72⟩,
  ⟨346, 256, 8, 8, 40⟩,
  ⟨346, 258, 8, 8, 64⟩,
  ⟨346, 264, 8, 8, 64⟩,
  ⟨346, 266, 8, 8, 72⟩,
  ⟨346, 272, 8, 8, 64⟩,
  ⟨346, 274, 8, 8, 72⟩,
  ⟨346, 320, 8, 8, 64⟩,
  ⟨346, 322, 8, 8, 72⟩,
  ⟨346, 328, 6, 8, 70⟩,
  ⟨346, 330, 6, 8, 64⟩,
  ⟨346, 336, 6, 8, 70⟩,
  ⟨346, 338, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range344Keys : erdos1011PriceS10A4L5Range344Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range344Domain 344 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range344Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range344Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range344 {R J : Nat}
    (hR : 344 ≤ R ∧ R < 347) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range344Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range344Keys erdos1011PriceS10A4L5Range344Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range344

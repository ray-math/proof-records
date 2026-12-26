import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range343Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range343Table : List Erdos1011PriceWitness := [
  ⟨343, 1, 8, 8, 48⟩,
  ⟨343, 2, 8, 8, 48⟩,
  ⟨343, 4, 8, 6, 48⟩,
  ⟨343, 5, 6, 8, 74⟩,
  ⟨343, 16, 8, 4, 46⟩,
  ⟨343, 17, 6, 8, 76⟩,
  ⟨343, 18, 6, 8, 76⟩,
  ⟨343, 20, 8, 6, 80⟩,
  ⟨343, 21, 6, 8, 88⟩,
  ⟨343, 64, 8, 4, 46⟩,
  ⟨343, 65, 6, 8, 76⟩,
  ⟨343, 66, 6, 8, 76⟩,
  ⟨343, 68, 8, 6, 78⟩,
  ⟨343, 69, 6, 8, 88⟩,
  ⟨343, 80, 8, 6, 76⟩,
  ⟨343, 81, 6, 8, 90⟩,
  ⟨343, 82, 6, 8, 90⟩,
  ⟨343, 84, 6, 6, 96⟩,
  ⟨343, 85, 6, 8, 90⟩,
  ⟨343, 256, 8, 6, 48⟩,
  ⟨343, 258, 6, 8, 74⟩,
  ⟨343, 260, 6, 8, 80⟩,
  ⟨343, 272, 8, 6, 78⟩,
  ⟨343, 274, 6, 8, 88⟩,
  ⟨343, 276, 6, 8, 94⟩,
  ⟨343, 320, 8, 6, 80⟩,
  ⟨343, 322, 6, 8, 88⟩,
  ⟨343, 324, 6, 8, 94⟩,
  ⟨343, 336, 6, 6, 96⟩,
  ⟨343, 338, 6, 8, 90⟩,
  ⟨343, 340, 6, 8, 96⟩,
  ⟨344, 8, 8, 8, 32⟩,
  ⟨344, 16, 8, 8, 32⟩,
  ⟨344, 64, 8, 6, 32⟩,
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
  ⟨345, 9, 6, 8, 60⟩,
  ⟨345, 16, 8, 8, 40⟩,
  ⟨345, 17, 6, 8, 64⟩,
  ⟨345, 64, 8, 6, 38⟩,
  ⟨345, 65, 8, 8, 64⟩,
  ⟨345, 72, 8, 8, 64⟩,
  ⟨345, 73, 6, 8, 68⟩,
  ⟨345, 80, 8, 8, 64⟩,
  ⟨345, 81, 6, 8, 72⟩,
  ⟨345, 256, 8, 8, 40⟩,
  ⟨345, 264, 6, 8, 64⟩,
  ⟨345, 272, 8, 8, 64⟩,
  ⟨345, 320, 8, 8, 64⟩,
  ⟨345, 328, 6, 8, 72⟩,
  ⟨345, 336, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L9Range343Keys : erdos1011PriceS10A4L9Range343Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range343Domain 343 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range343Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range343Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range343 {R J : Nat}
    (hR : 343 ≤ R ∧ R < 346) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range343Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range343Keys erdos1011PriceS10A4L9Range343Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range343

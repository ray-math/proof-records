import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range467Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range467Table : List Erdos1011PriceWitness := [
  ⟨467, 1, 8, 8, 48⟩,
  ⟨467, 2, 8, 6, 48⟩,
  ⟨467, 16, 8, 6, 48⟩,
  ⟨467, 18, 6, 8, 80⟩,
  ⟨467, 64, 8, 8, 48⟩,
  ⟨467, 65, 6, 8, 76⟩,
  ⟨467, 66, 6, 8, 78⟩,
  ⟨467, 80, 6, 8, 78⟩,
  ⟨467, 82, 6, 8, 90⟩,
  ⟨467, 128, 8, 8, 48⟩,
  ⟨467, 129, 6, 8, 76⟩,
  ⟨467, 130, 6, 8, 78⟩,
  ⟨467, 144, 6, 8, 78⟩,
  ⟨467, 146, 6, 8, 90⟩,
  ⟨467, 192, 6, 8, 76⟩,
  ⟨467, 193, 6, 8, 86⟩,
  ⟨467, 194, 6, 8, 88⟩,
  ⟨467, 208, 6, 8, 88⟩,
  ⟨467, 210, 6, 8, 88⟩,
  ⟨467, 256, 8, 8, 48⟩,
  ⟨467, 257, 6, 8, 76⟩,
  ⟨467, 258, 6, 8, 78⟩,
  ⟨467, 272, 6, 8, 78⟩,
  ⟨467, 274, 6, 8, 90⟩,
  ⟨467, 320, 6, 8, 76⟩,
  ⟨467, 321, 6, 8, 86⟩,
  ⟨467, 322, 6, 8, 88⟩,
  ⟨467, 336, 6, 8, 88⟩,
  ⟨467, 338, 6, 8, 88⟩,
  ⟨467, 384, 6, 8, 76⟩,
  ⟨467, 385, 6, 8, 86⟩,
  ⟨467, 386, 6, 8, 88⟩,
  ⟨467, 400, 6, 8, 88⟩,
  ⟨467, 402, 6, 8, 88⟩,
  ⟨467, 448, 6, 8, 86⟩,
  ⟨467, 449, 4, 8, 84⟩,
  ⟨467, 450, 6, 8, 86⟩,
  ⟨467, 464, 6, 8, 86⟩,
  ⟨468, 4, 8, 6, 40⟩,
  ⟨468, 16, 8, 6, 40⟩,
  ⟨468, 20, 8, 8, 64⟩,
  ⟨468, 64, 8, 8, 40⟩,
  ⟨468, 68, 8, 8, 64⟩,
  ⟨468, 80, 8, 8, 64⟩,
  ⟨468, 84, 8, 8, 72⟩,
  ⟨468, 128, 8, 8, 40⟩,
  ⟨468, 132, 8, 8, 64⟩,
  ⟨468, 144, 8, 8, 64⟩,
  ⟨468, 148, 8, 8, 72⟩,
  ⟨468, 192, 8, 8, 64⟩,
  ⟨468, 196, 8, 8, 72⟩,
  ⟨468, 208, 8, 8, 72⟩,
  ⟨468, 212, 8, 8, 64⟩,
  ⟨468, 256, 8, 8, 40⟩,
  ⟨468, 260, 8, 8, 64⟩,
  ⟨468, 272, 8, 8, 64⟩,
  ⟨468, 276, 8, 8, 72⟩,
  ⟨468, 320, 8, 8, 64⟩,
  ⟨468, 324, 8, 8, 72⟩,
  ⟨468, 336, 8, 8, 72⟩,
  ⟨468, 340, 8, 8, 64⟩,
  ⟨468, 384, 8, 8, 64⟩,
  ⟨468, 388, 8, 8, 72⟩,
  ⟨468, 400, 8, 8, 72⟩,
  ⟨468, 404, 8, 8, 64⟩,
  ⟨468, 448, 6, 8, 64⟩,
  ⟨468, 452, 4, 8, 58⟩,
  ⟨468, 464, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range467Keys : erdos1011PriceS10A4L5Range467Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range467Domain 467 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range467Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range467Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range467 {R J : Nat}
    (hR : 467 ≤ R ∧ R < 469) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range467Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range467Keys erdos1011PriceS10A4L5Range467Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range467

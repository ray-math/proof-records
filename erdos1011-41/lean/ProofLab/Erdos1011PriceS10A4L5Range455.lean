import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range455Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range455Table : List Erdos1011PriceWitness := [
  ⟨455, 1, 8, 6, 48⟩,
  ⟨455, 2, 8, 8, 48⟩,
  ⟨455, 4, 8, 6, 48⟩,
  ⟨455, 5, 6, 8, 80⟩,
  ⟨455, 64, 8, 8, 48⟩,
  ⟨455, 65, 6, 8, 78⟩,
  ⟨455, 66, 6, 8, 76⟩,
  ⟨455, 68, 6, 8, 78⟩,
  ⟨455, 69, 6, 8, 90⟩,
  ⟨455, 128, 8, 8, 48⟩,
  ⟨455, 129, 6, 8, 78⟩,
  ⟨455, 130, 6, 8, 76⟩,
  ⟨455, 132, 6, 8, 78⟩,
  ⟨455, 133, 6, 8, 90⟩,
  ⟨455, 192, 6, 8, 76⟩,
  ⟨455, 193, 6, 8, 88⟩,
  ⟨455, 194, 6, 8, 86⟩,
  ⟨455, 196, 6, 8, 88⟩,
  ⟨455, 197, 6, 8, 88⟩,
  ⟨455, 256, 8, 8, 48⟩,
  ⟨455, 257, 6, 8, 78⟩,
  ⟨455, 258, 6, 8, 76⟩,
  ⟨455, 260, 6, 8, 78⟩,
  ⟨455, 261, 6, 8, 90⟩,
  ⟨455, 320, 6, 8, 76⟩,
  ⟨455, 321, 6, 8, 88⟩,
  ⟨455, 322, 6, 8, 86⟩,
  ⟨455, 324, 6, 8, 88⟩,
  ⟨455, 325, 6, 8, 88⟩,
  ⟨455, 384, 6, 8, 76⟩,
  ⟨455, 385, 6, 8, 88⟩,
  ⟨455, 386, 6, 8, 86⟩,
  ⟨455, 388, 6, 8, 88⟩,
  ⟨455, 389, 6, 8, 88⟩,
  ⟨455, 448, 6, 8, 86⟩,
  ⟨455, 449, 6, 8, 86⟩,
  ⟨455, 450, 4, 8, 84⟩,
  ⟨455, 452, 6, 8, 86⟩,
  ⟨456, 8, 8, 8, 32⟩,
  ⟨456, 64, 8, 8, 32⟩,
  ⟨456, 72, 8, 8, 48⟩,
  ⟨456, 128, 8, 8, 32⟩,
  ⟨456, 136, 8, 8, 48⟩,
  ⟨456, 192, 8, 8, 48⟩,
  ⟨456, 200, 8, 8, 48⟩,
  ⟨456, 256, 8, 8, 32⟩,
  ⟨456, 264, 8, 8, 48⟩,
  ⟨456, 320, 8, 8, 48⟩,
  ⟨456, 328, 8, 8, 48⟩,
  ⟨456, 384, 8, 8, 48⟩,
  ⟨456, 392, 8, 8, 48⟩,
  ⟨456, 448, 6, 8, 46⟩,
  ⟨456, 456, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range455Keys : erdos1011PriceS10A4L5Range455Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range455Domain 455 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range455Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range455Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range455 {R J : Nat}
    (hR : 455 ≤ R ∧ R < 457) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range455Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range455Keys erdos1011PriceS10A4L5Range455Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range455

import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range365Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range365Table : List Erdos1011PriceWitness := [
  ⟨365, 1, 8, 4, 46⟩,
  ⟨365, 4, 8, 6, 48⟩,
  ⟨365, 5, 8, 6, 80⟩,
  ⟨365, 8, 8, 6, 48⟩,
  ⟨365, 9, 8, 6, 80⟩,
  ⟨365, 32, 8, 8, 48⟩,
  ⟨365, 33, 8, 8, 80⟩,
  ⟨365, 36, 8, 8, 80⟩,
  ⟨365, 37, 6, 8, 96⟩,
  ⟨365, 40, 8, 8, 80⟩,
  ⟨365, 41, 6, 8, 96⟩,
  ⟨365, 64, 8, 8, 48⟩,
  ⟨365, 65, 8, 8, 80⟩,
  ⟨365, 68, 8, 8, 80⟩,
  ⟨365, 69, 6, 8, 96⟩,
  ⟨365, 72, 8, 8, 80⟩,
  ⟨365, 73, 6, 8, 96⟩,
  ⟨365, 96, 6, 8, 76⟩,
  ⟨365, 97, 6, 8, 90⟩,
  ⟨365, 100, 6, 8, 88⟩,
  ⟨365, 101, 6, 8, 90⟩,
  ⟨365, 104, 6, 8, 88⟩,
  ⟨365, 105, 6, 8, 90⟩,
  ⟨365, 256, 8, 8, 48⟩,
  ⟨365, 257, 8, 8, 80⟩,
  ⟨365, 260, 8, 8, 80⟩,
  ⟨365, 261, 6, 8, 96⟩,
  ⟨365, 264, 8, 8, 80⟩,
  ⟨365, 265, 6, 8, 96⟩,
  ⟨365, 288, 6, 8, 76⟩,
  ⟨365, 289, 6, 8, 90⟩,
  ⟨365, 292, 6, 8, 88⟩,
  ⟨365, 293, 6, 8, 90⟩,
  ⟨365, 296, 6, 8, 88⟩,
  ⟨365, 297, 6, 8, 90⟩,
  ⟨365, 320, 6, 8, 76⟩,
  ⟨365, 321, 6, 8, 90⟩,
  ⟨365, 324, 6, 8, 88⟩,
  ⟨365, 325, 6, 8, 90⟩,
  ⟨365, 328, 6, 8, 88⟩,
  ⟨365, 329, 6, 8, 90⟩,
  ⟨365, 352, 4, 8, 82⟩,
  ⟨365, 353, 4, 8, 84⟩,
  ⟨365, 356, 4, 8, 76⟩,
  ⟨365, 360, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range365Keys : erdos1011PriceS10A4L5Range365Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range365Domain 365 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range365Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range365Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range365 {R J : Nat}
    (hR : 365 ≤ R ∧ R < 366) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range365Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range365Keys erdos1011PriceS10A4L5Range365Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range365

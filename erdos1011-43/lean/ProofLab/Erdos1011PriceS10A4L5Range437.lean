import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range437Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 8, 6, 48⟩,
  ⟨437, 4, 8, 4, 46⟩,
  ⟨437, 5, 8, 6, 80⟩,
  ⟨437, 16, 8, 6, 48⟩,
  ⟨437, 20, 8, 6, 80⟩,
  ⟨437, 32, 8, 8, 48⟩,
  ⟨437, 33, 8, 8, 80⟩,
  ⟨437, 36, 8, 8, 80⟩,
  ⟨437, 37, 6, 8, 96⟩,
  ⟨437, 48, 8, 8, 80⟩,
  ⟨437, 52, 6, 8, 96⟩,
  ⟨437, 128, 8, 8, 48⟩,
  ⟨437, 129, 8, 8, 80⟩,
  ⟨437, 132, 8, 8, 80⟩,
  ⟨437, 133, 6, 8, 96⟩,
  ⟨437, 144, 8, 8, 80⟩,
  ⟨437, 148, 6, 8, 96⟩,
  ⟨437, 160, 6, 8, 76⟩,
  ⟨437, 161, 6, 8, 88⟩,
  ⟨437, 164, 6, 8, 90⟩,
  ⟨437, 165, 6, 8, 90⟩,
  ⟨437, 176, 6, 8, 88⟩,
  ⟨437, 180, 6, 8, 90⟩,
  ⟨437, 256, 8, 8, 48⟩,
  ⟨437, 257, 8, 8, 80⟩,
  ⟨437, 260, 8, 8, 80⟩,
  ⟨437, 261, 6, 8, 96⟩,
  ⟨437, 272, 8, 8, 80⟩,
  ⟨437, 276, 6, 8, 96⟩,
  ⟨437, 288, 6, 8, 76⟩,
  ⟨437, 289, 6, 8, 88⟩,
  ⟨437, 292, 6, 8, 90⟩,
  ⟨437, 293, 6, 8, 90⟩,
  ⟨437, 304, 6, 8, 88⟩,
  ⟨437, 308, 6, 8, 90⟩,
  ⟨437, 384, 6, 8, 76⟩,
  ⟨437, 385, 6, 8, 88⟩,
  ⟨437, 388, 6, 8, 90⟩,
  ⟨437, 389, 6, 8, 90⟩,
  ⟨437, 400, 6, 8, 88⟩,
  ⟨437, 404, 6, 8, 90⟩,
  ⟨437, 416, 4, 8, 82⟩,
  ⟨437, 417, 4, 8, 76⟩,
  ⟨437, 420, 4, 8, 84⟩,
  ⟨437, 432, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range437Keys : erdos1011PriceS10A4L5Range437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range437Domain 437 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range437Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 438) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range437Keys erdos1011PriceS10A4L5Range437Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range437

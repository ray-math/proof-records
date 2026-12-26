import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range437Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range437Table : List Erdos1011PriceWitness := [
  ⟨437, 1, 8, 6, 48⟩,
  ⟨437, 4, 8, 4, 46⟩,
  ⟨437, 5, 6, 6, 78⟩,
  ⟨437, 16, 8, 6, 48⟩,
  ⟨437, 17, 6, 8, 76⟩,
  ⟨437, 20, 6, 6, 78⟩,
  ⟨437, 21, 6, 8, 90⟩,
  ⟨437, 32, 8, 6, 48⟩,
  ⟨437, 33, 6, 8, 76⟩,
  ⟨437, 36, 6, 6, 76⟩,
  ⟨437, 37, 6, 8, 90⟩,
  ⟨437, 128, 8, 6, 48⟩,
  ⟨437, 129, 6, 8, 76⟩,
  ⟨437, 132, 6, 6, 76⟩,
  ⟨437, 133, 6, 8, 90⟩,
  ⟨437, 144, 6, 8, 76⟩,
  ⟨437, 145, 6, 8, 88⟩,
  ⟨437, 148, 6, 8, 90⟩,
  ⟨437, 149, 6, 8, 90⟩,
  ⟨437, 160, 6, 8, 76⟩,
  ⟨437, 161, 6, 8, 88⟩,
  ⟨437, 164, 6, 8, 90⟩,
  ⟨437, 165, 6, 8, 90⟩,
  ⟨437, 256, 6, 8, 46⟩,
  ⟨437, 260, 6, 8, 72⟩,
  ⟨437, 272, 6, 8, 70⟩,
  ⟨437, 276, 6, 8, 84⟩,
  ⟨437, 288, 6, 8, 70⟩,
  ⟨437, 292, 6, 8, 84⟩,
  ⟨438, 2, 6, 6, 48⟩,
  ⟨438, 4, 6, 6, 48⟩,
  ⟨438, 16, 6, 6, 48⟩,
  ⟨438, 18, 6, 8, 72⟩,
  ⟨438, 20, 6, 8, 72⟩,
  ⟨438, 32, 6, 6, 48⟩,
  ⟨438, 34, 6, 8, 72⟩,
  ⟨438, 36, 6, 8, 72⟩,
  ⟨438, 128, 6, 6, 48⟩,
  ⟨438, 130, 6, 8, 72⟩,
  ⟨438, 132, 6, 8, 72⟩,
  ⟨438, 144, 6, 8, 72⟩,
  ⟨438, 146, 6, 8, 84⟩,
  ⟨438, 148, 6, 8, 84⟩,
  ⟨438, 160, 6, 8, 72⟩,
  ⟨438, 162, 6, 8, 84⟩,
  ⟨438, 164, 6, 8, 84⟩,
  ⟨438, 256, 6, 6, 48⟩,
  ⟨438, 258, 6, 8, 72⟩,
  ⟨438, 260, 6, 8, 72⟩,
  ⟨438, 272, 6, 8, 72⟩,
  ⟨438, 274, 6, 8, 84⟩,
  ⟨438, 276, 6, 8, 84⟩,
  ⟨438, 288, 6, 8, 72⟩,
  ⟨438, 290, 6, 8, 84⟩,
  ⟨438, 292, 6, 8, 84⟩]

theorem erdos1011PriceS10A4L9Range437Keys : erdos1011PriceS10A4L9Range437Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range437Domain 437 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range437Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range437Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range437 {R J : Nat}
    (hR : 437 ≤ R ∧ R < 439) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range437Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range437Keys erdos1011PriceS10A4L9Range437Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range437

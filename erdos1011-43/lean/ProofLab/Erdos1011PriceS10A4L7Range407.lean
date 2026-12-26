import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range407Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range407Table : List Erdos1011PriceWitness := [
  ⟨407, 1, 8, 6, 48⟩,
  ⟨407, 2, 6, 8, 48⟩,
  ⟨407, 4, 8, 6, 46⟩,
  ⟨407, 5, 6, 6, 76⟩,
  ⟨407, 16, 8, 4, 46⟩,
  ⟨407, 17, 6, 6, 74⟩,
  ⟨407, 18, 6, 8, 74⟩,
  ⟨407, 20, 6, 6, 76⟩,
  ⟨407, 21, 6, 8, 90⟩,
  ⟨407, 128, 6, 8, 48⟩,
  ⟨407, 129, 6, 8, 72⟩,
  ⟨407, 130, 6, 8, 70⟩,
  ⟨407, 132, 6, 8, 74⟩,
  ⟨407, 133, 6, 8, 86⟩,
  ⟨407, 144, 6, 8, 74⟩,
  ⟨407, 145, 6, 8, 86⟩,
  ⟨407, 146, 6, 8, 84⟩,
  ⟨407, 148, 6, 8, 88⟩,
  ⟨407, 149, 6, 8, 88⟩,
  ⟨407, 256, 6, 8, 48⟩,
  ⟨407, 257, 6, 8, 72⟩,
  ⟨407, 258, 6, 8, 70⟩,
  ⟨407, 260, 6, 8, 74⟩,
  ⟨407, 261, 6, 8, 86⟩,
  ⟨407, 272, 6, 8, 74⟩,
  ⟨407, 273, 6, 8, 86⟩,
  ⟨407, 274, 6, 8, 84⟩,
  ⟨407, 276, 6, 8, 88⟩,
  ⟨407, 277, 6, 8, 88⟩,
  ⟨407, 384, 6, 8, 70⟩,
  ⟨407, 385, 6, 8, 82⟩,
  ⟨407, 386, 4, 8, 76⟩,
  ⟨407, 388, 6, 8, 84⟩,
  ⟨407, 389, 4, 8, 84⟩,
  ⟨407, 400, 6, 8, 84⟩,
  ⟨407, 401, 6, 8, 84⟩,
  ⟨407, 402, 4, 8, 78⟩,
  ⟨407, 404, 6, 8, 86⟩,
  ⟨408, 8, 8, 8, 32⟩,
  ⟨408, 16, 8, 8, 32⟩,
  ⟨408, 128, 8, 8, 32⟩,
  ⟨408, 136, 8, 8, 48⟩,
  ⟨408, 144, 8, 8, 48⟩,
  ⟨408, 256, 8, 8, 32⟩,
  ⟨408, 264, 8, 8, 48⟩,
  ⟨408, 272, 8, 8, 48⟩,
  ⟨408, 384, 8, 8, 48⟩,
  ⟨408, 392, 6, 8, 48⟩,
  ⟨408, 400, 6, 8, 48⟩,
  ⟨409, 1, 8, 6, 40⟩,
  ⟨409, 8, 8, 8, 40⟩,
  ⟨409, 9, 8, 8, 64⟩,
  ⟨409, 16, 8, 8, 40⟩,
  ⟨409, 17, 8, 8, 64⟩,
  ⟨409, 128, 8, 8, 40⟩,
  ⟨409, 129, 8, 8, 64⟩,
  ⟨409, 136, 8, 8, 64⟩,
  ⟨409, 137, 6, 8, 72⟩,
  ⟨409, 144, 8, 8, 64⟩,
  ⟨409, 145, 6, 8, 72⟩,
  ⟨409, 256, 8, 8, 40⟩,
  ⟨409, 257, 8, 8, 64⟩,
  ⟨409, 264, 8, 8, 64⟩,
  ⟨409, 265, 6, 8, 72⟩,
  ⟨409, 272, 8, 8, 64⟩,
  ⟨409, 273, 6, 8, 72⟩,
  ⟨409, 384, 6, 8, 62⟩,
  ⟨409, 385, 6, 8, 68⟩,
  ⟨409, 392, 6, 8, 66⟩,
  ⟨409, 393, 6, 8, 60⟩,
  ⟨409, 400, 6, 8, 66⟩,
  ⟨409, 401, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range407Keys : erdos1011PriceS10A4L7Range407Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range407Domain 407 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range407Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range407Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range407 {R J : Nat}
    (hR : 407 ≤ R ∧ R < 410) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range407Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range407Keys erdos1011PriceS10A4L7Range407Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range407

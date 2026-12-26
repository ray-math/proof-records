import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range358Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range358Table : List Erdos1011PriceWitness := [
  ⟨358, 2, 8, 8, 40⟩,
  ⟨358, 4, 8, 8, 40⟩,
  ⟨358, 32, 8, 8, 40⟩,
  ⟨358, 34, 8, 8, 64⟩,
  ⟨358, 36, 8, 8, 64⟩,
  ⟨358, 64, 8, 8, 40⟩,
  ⟨358, 66, 8, 8, 64⟩,
  ⟨358, 68, 8, 8, 64⟩,
  ⟨358, 96, 8, 8, 64⟩,
  ⟨358, 98, 8, 8, 72⟩,
  ⟨358, 100, 8, 8, 72⟩,
  ⟨358, 256, 8, 8, 40⟩,
  ⟨358, 258, 8, 8, 64⟩,
  ⟨358, 260, 8, 8, 64⟩,
  ⟨358, 288, 8, 8, 64⟩,
  ⟨358, 290, 8, 8, 72⟩,
  ⟨358, 292, 8, 8, 72⟩,
  ⟨358, 320, 8, 8, 64⟩,
  ⟨358, 322, 8, 8, 72⟩,
  ⟨358, 324, 8, 8, 72⟩,
  ⟨358, 352, 6, 8, 68⟩,
  ⟨358, 354, 6, 8, 60⟩,
  ⟨358, 356, 6, 8, 60⟩,
  ⟨359, 1, 8, 6, 48⟩,
  ⟨359, 2, 8, 8, 48⟩,
  ⟨359, 4, 8, 6, 48⟩,
  ⟨359, 5, 6, 8, 80⟩,
  ⟨359, 32, 8, 8, 48⟩,
  ⟨359, 33, 6, 8, 78⟩,
  ⟨359, 34, 6, 8, 76⟩,
  ⟨359, 36, 6, 8, 78⟩,
  ⟨359, 37, 6, 8, 90⟩,
  ⟨359, 64, 8, 8, 48⟩,
  ⟨359, 65, 6, 8, 78⟩,
  ⟨359, 66, 6, 8, 76⟩,
  ⟨359, 68, 6, 8, 78⟩,
  ⟨359, 69, 6, 8, 90⟩,
  ⟨359, 96, 6, 8, 76⟩,
  ⟨359, 97, 6, 8, 88⟩,
  ⟨359, 98, 6, 8, 86⟩,
  ⟨359, 100, 6, 8, 88⟩,
  ⟨359, 101, 6, 8, 88⟩,
  ⟨359, 256, 8, 8, 48⟩,
  ⟨359, 257, 6, 8, 78⟩,
  ⟨359, 258, 6, 8, 76⟩,
  ⟨359, 260, 6, 8, 78⟩,
  ⟨359, 261, 6, 8, 90⟩,
  ⟨359, 288, 6, 8, 76⟩,
  ⟨359, 289, 6, 8, 88⟩,
  ⟨359, 290, 6, 8, 86⟩,
  ⟨359, 292, 6, 8, 88⟩,
  ⟨359, 293, 6, 8, 88⟩,
  ⟨359, 320, 6, 8, 76⟩,
  ⟨359, 321, 6, 8, 88⟩,
  ⟨359, 322, 6, 8, 86⟩,
  ⟨359, 324, 6, 8, 88⟩,
  ⟨359, 325, 6, 8, 88⟩,
  ⟨359, 352, 6, 8, 86⟩,
  ⟨359, 353, 6, 8, 86⟩,
  ⟨359, 354, 4, 8, 84⟩,
  ⟨359, 356, 6, 8, 86⟩,
  ⟨360, 8, 8, 8, 32⟩,
  ⟨360, 32, 8, 8, 32⟩,
  ⟨360, 40, 8, 8, 48⟩,
  ⟨360, 64, 8, 8, 32⟩,
  ⟨360, 72, 8, 8, 48⟩,
  ⟨360, 96, 8, 8, 48⟩,
  ⟨360, 104, 8, 8, 48⟩,
  ⟨360, 256, 8, 8, 32⟩,
  ⟨360, 264, 8, 8, 48⟩,
  ⟨360, 288, 8, 8, 48⟩,
  ⟨360, 296, 8, 8, 48⟩,
  ⟨360, 320, 8, 8, 48⟩,
  ⟨360, 328, 8, 8, 48⟩,
  ⟨360, 352, 6, 8, 46⟩,
  ⟨360, 360, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range358Keys : erdos1011PriceS10A4L5Range358Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range358Domain 358 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range358Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range358Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range358 {R J : Nat}
    (hR : 358 ≤ R ∧ R < 361) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range358Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range358Keys erdos1011PriceS10A4L5Range358Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range358

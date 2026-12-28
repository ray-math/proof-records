import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range359Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range359Table : List Erdos1011PriceWitness := [
  ⟨359, 1, 8, 8, 48⟩,
  ⟨359, 2, 8, 8, 48⟩,
  ⟨359, 4, 8, 6, 48⟩,
  ⟨359, 5, 6, 8, 78⟩,
  ⟨359, 32, 8, 6, 48⟩,
  ⟨359, 33, 6, 8, 78⟩,
  ⟨359, 34, 6, 8, 78⟩,
  ⟨359, 36, 6, 8, 80⟩,
  ⟨359, 37, 6, 8, 90⟩,
  ⟨359, 64, 8, 8, 48⟩,
  ⟨359, 66, 6, 8, 76⟩,
  ⟨359, 68, 6, 8, 78⟩,
  ⟨359, 256, 8, 8, 48⟩,
  ⟨359, 257, 6, 8, 76⟩,
  ⟨359, 258, 6, 8, 76⟩,
  ⟨359, 260, 6, 8, 78⟩,
  ⟨359, 261, 6, 8, 88⟩,
  ⟨359, 288, 6, 8, 78⟩,
  ⟨359, 289, 6, 8, 88⟩,
  ⟨359, 290, 6, 8, 88⟩,
  ⟨359, 292, 6, 8, 90⟩,
  ⟨359, 293, 6, 8, 88⟩,
  ⟨359, 320, 6, 8, 76⟩,
  ⟨359, 322, 6, 8, 86⟩,
  ⟨359, 324, 6, 8, 88⟩,
  ⟨360, 8, 8, 8, 32⟩,
  ⟨360, 32, 8, 8, 32⟩,
  ⟨360, 40, 8, 8, 48⟩,
  ⟨360, 64, 8, 8, 32⟩,
  ⟨360, 72, 8, 8, 48⟩,
  ⟨360, 256, 8, 8, 32⟩,
  ⟨360, 264, 8, 8, 48⟩,
  ⟨360, 288, 8, 8, 48⟩,
  ⟨360, 296, 8, 8, 48⟩,
  ⟨360, 320, 8, 8, 48⟩,
  ⟨360, 328, 8, 8, 48⟩,
  ⟨361, 1, 8, 8, 40⟩,
  ⟨361, 8, 8, 6, 40⟩,
  ⟨361, 9, 8, 8, 64⟩,
  ⟨361, 32, 8, 8, 40⟩,
  ⟨361, 33, 8, 8, 64⟩,
  ⟨361, 40, 8, 8, 64⟩,
  ⟨361, 41, 8, 8, 72⟩,
  ⟨361, 64, 8, 8, 40⟩,
  ⟨361, 72, 8, 8, 64⟩,
  ⟨361, 256, 8, 8, 40⟩,
  ⟨361, 257, 8, 8, 64⟩,
  ⟨361, 264, 8, 8, 64⟩,
  ⟨361, 265, 8, 8, 72⟩,
  ⟨361, 288, 8, 8, 64⟩,
  ⟨361, 289, 8, 8, 72⟩,
  ⟨361, 296, 8, 8, 72⟩,
  ⟨361, 297, 8, 8, 64⟩,
  ⟨361, 320, 8, 8, 64⟩,
  ⟨361, 328, 6, 8, 72⟩,
  ⟨362, 2, 8, 6, 40⟩,
  ⟨362, 8, 8, 6, 40⟩,
  ⟨362, 10, 8, 8, 64⟩,
  ⟨362, 32, 8, 8, 40⟩,
  ⟨362, 34, 8, 8, 64⟩,
  ⟨362, 40, 8, 8, 64⟩,
  ⟨362, 42, 8, 8, 72⟩,
  ⟨362, 64, 8, 8, 40⟩,
  ⟨362, 66, 8, 8, 64⟩,
  ⟨362, 72, 8, 8, 64⟩,
  ⟨362, 74, 8, 8, 72⟩,
  ⟨362, 256, 8, 8, 40⟩,
  ⟨362, 258, 8, 8, 64⟩,
  ⟨362, 264, 8, 8, 64⟩,
  ⟨362, 266, 8, 8, 72⟩,
  ⟨362, 288, 6, 8, 64⟩,
  ⟨362, 290, 6, 8, 70⟩,
  ⟨362, 296, 6, 8, 70⟩,
  ⟨362, 298, 6, 8, 64⟩,
  ⟨362, 320, 6, 8, 64⟩,
  ⟨362, 322, 6, 8, 70⟩,
  ⟨362, 328, 6, 8, 70⟩,
  ⟨362, 330, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range359Keys : erdos1011PriceS10A4L7Range359Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range359Domain 359 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range359Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range359Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range359 {R J : Nat}
    (hR : 359 ≤ R ∧ R < 363) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range359Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range359Keys erdos1011PriceS10A4L7Range359Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range359

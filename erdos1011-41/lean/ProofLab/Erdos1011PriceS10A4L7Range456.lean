import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range456Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range456Table : List Erdos1011PriceWitness := [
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
  ⟨456, 384, 6, 8, 48⟩,
  ⟨456, 392, 6, 8, 46⟩,
  ⟨456, 448, 6, 8, 46⟩,
  ⟨456, 456, 0, 8, 32⟩,
  ⟨457, 1, 8, 8, 40⟩,
  ⟨457, 8, 8, 6, 40⟩,
  ⟨457, 9, 8, 8, 64⟩,
  ⟨457, 64, 8, 8, 40⟩,
  ⟨457, 72, 8, 8, 64⟩,
  ⟨457, 128, 8, 8, 40⟩,
  ⟨457, 129, 8, 8, 64⟩,
  ⟨457, 136, 8, 8, 64⟩,
  ⟨457, 137, 6, 8, 72⟩,
  ⟨457, 192, 8, 8, 64⟩,
  ⟨457, 200, 6, 8, 72⟩,
  ⟨457, 256, 8, 8, 40⟩,
  ⟨457, 257, 8, 8, 64⟩,
  ⟨457, 264, 8, 8, 64⟩,
  ⟨457, 265, 6, 8, 72⟩,
  ⟨457, 320, 8, 8, 64⟩,
  ⟨457, 328, 6, 8, 72⟩,
  ⟨457, 384, 6, 8, 62⟩,
  ⟨457, 385, 6, 8, 66⟩,
  ⟨457, 392, 6, 8, 68⟩,
  ⟨457, 393, 6, 8, 60⟩,
  ⟨457, 448, 6, 8, 66⟩,
  ⟨457, 456, 6, 8, 60⟩,
  ⟨458, 2, 8, 6, 38⟩,
  ⟨458, 8, 8, 6, 40⟩,
  ⟨458, 10, 8, 6, 64⟩,
  ⟨458, 64, 8, 6, 40⟩,
  ⟨458, 66, 8, 6, 64⟩,
  ⟨458, 72, 8, 6, 64⟩,
  ⟨458, 74, 8, 8, 72⟩,
  ⟨458, 128, 8, 8, 40⟩,
  ⟨458, 130, 8, 8, 64⟩,
  ⟨458, 136, 8, 8, 64⟩,
  ⟨458, 138, 8, 8, 72⟩,
  ⟨458, 192, 8, 8, 64⟩,
  ⟨458, 194, 8, 8, 72⟩,
  ⟨458, 200, 8, 8, 72⟩,
  ⟨458, 202, 8, 8, 64⟩,
  ⟨458, 256, 8, 8, 40⟩,
  ⟨458, 258, 8, 8, 64⟩,
  ⟨458, 264, 8, 8, 64⟩,
  ⟨458, 266, 8, 8, 72⟩,
  ⟨458, 320, 8, 8, 64⟩,
  ⟨458, 322, 8, 8, 72⟩,
  ⟨458, 328, 8, 8, 72⟩,
  ⟨458, 330, 8, 8, 64⟩,
  ⟨458, 384, 6, 8, 56⟩,
  ⟨458, 386, 6, 8, 64⟩,
  ⟨458, 392, 4, 8, 62⟩,
  ⟨458, 394, 4, 8, 58⟩,
  ⟨458, 448, 4, 8, 62⟩,
  ⟨458, 450, 4, 8, 58⟩,
  ⟨458, 456, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L7Range456Keys : erdos1011PriceS10A4L7Range456Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range456Domain 456 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range456Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range456Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range456 {R J : Nat}
    (hR : 456 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range456Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range456Keys erdos1011PriceS10A4L7Range456Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range456

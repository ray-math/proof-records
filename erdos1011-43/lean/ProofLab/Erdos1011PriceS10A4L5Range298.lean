import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range298Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range298Table : List Erdos1011PriceWitness := [
  ⟨298, 2, 8, 8, 32⟩,
  ⟨298, 8, 8, 8, 32⟩,
  ⟨298, 10, 8, 8, 48⟩,
  ⟨298, 32, 8, 8, 32⟩,
  ⟨298, 34, 8, 8, 48⟩,
  ⟨298, 40, 8, 8, 48⟩,
  ⟨298, 42, 8, 8, 48⟩,
  ⟨298, 256, 8, 8, 32⟩,
  ⟨298, 258, 8, 8, 48⟩,
  ⟨298, 264, 8, 8, 48⟩,
  ⟨298, 266, 8, 8, 48⟩,
  ⟨298, 288, 8, 8, 48⟩,
  ⟨298, 290, 8, 8, 48⟩,
  ⟨298, 296, 8, 8, 48⟩,
  ⟨298, 298, 0, 8, 32⟩,
  ⟨299, 1, 8, 8, 40⟩,
  ⟨299, 2, 8, 8, 40⟩,
  ⟨299, 8, 8, 6, 40⟩,
  ⟨299, 9, 8, 8, 64⟩,
  ⟨299, 10, 8, 8, 64⟩,
  ⟨299, 32, 8, 8, 40⟩,
  ⟨299, 33, 8, 8, 64⟩,
  ⟨299, 34, 8, 8, 64⟩,
  ⟨299, 40, 8, 8, 64⟩,
  ⟨299, 41, 8, 8, 72⟩,
  ⟨299, 42, 8, 8, 72⟩,
  ⟨299, 256, 8, 8, 40⟩,
  ⟨299, 257, 8, 8, 64⟩,
  ⟨299, 258, 8, 8, 64⟩,
  ⟨299, 264, 8, 8, 64⟩,
  ⟨299, 265, 8, 8, 72⟩,
  ⟨299, 266, 8, 8, 72⟩,
  ⟨299, 288, 8, 8, 64⟩,
  ⟨299, 289, 6, 8, 70⟩,
  ⟨299, 290, 6, 8, 70⟩,
  ⟨299, 296, 8, 8, 72⟩,
  ⟨299, 297, 6, 8, 64⟩,
  ⟨299, 298, 6, 8, 64⟩,
  ⟨300, 4, 8, 8, 32⟩,
  ⟨300, 8, 8, 8, 32⟩,
  ⟨300, 32, 8, 8, 32⟩,
  ⟨300, 36, 8, 8, 48⟩,
  ⟨300, 40, 8, 8, 48⟩,
  ⟨300, 256, 8, 8, 32⟩,
  ⟨300, 260, 8, 8, 48⟩,
  ⟨300, 264, 8, 8, 48⟩,
  ⟨300, 288, 8, 8, 48⟩,
  ⟨300, 292, 8, 8, 48⟩,
  ⟨300, 296, 8, 8, 48⟩,
  ⟨301, 1, 8, 6, 40⟩,
  ⟨301, 4, 8, 8, 40⟩,
  ⟨301, 5, 8, 8, 64⟩,
  ⟨301, 8, 8, 8, 40⟩,
  ⟨301, 9, 8, 8, 64⟩,
  ⟨301, 32, 8, 8, 40⟩,
  ⟨301, 33, 8, 8, 64⟩,
  ⟨301, 36, 8, 8, 64⟩,
  ⟨301, 37, 8, 8, 72⟩,
  ⟨301, 40, 8, 8, 64⟩,
  ⟨301, 41, 8, 8, 72⟩,
  ⟨301, 256, 8, 8, 40⟩,
  ⟨301, 257, 8, 8, 64⟩,
  ⟨301, 260, 8, 8, 64⟩,
  ⟨301, 261, 8, 8, 72⟩,
  ⟨301, 264, 8, 8, 64⟩,
  ⟨301, 265, 8, 8, 72⟩,
  ⟨301, 288, 8, 8, 64⟩,
  ⟨301, 289, 8, 8, 72⟩,
  ⟨301, 292, 6, 8, 70⟩,
  ⟨301, 293, 6, 8, 64⟩,
  ⟨301, 296, 6, 8, 70⟩,
  ⟨301, 297, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range298Keys : erdos1011PriceS10A4L5Range298Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range298Domain 298 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range298Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range298Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range298 {R J : Nat}
    (hR : 298 ≤ R ∧ R < 302) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range298Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range298Keys erdos1011PriceS10A4L5Range298Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range298

import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range451Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range451Table : List Erdos1011PriceWitness := [
  ⟨451, 1, 8, 8, 40⟩,
  ⟨451, 2, 8, 6, 40⟩,
  ⟨451, 64, 8, 6, 40⟩,
  ⟨451, 65, 8, 8, 64⟩,
  ⟨451, 66, 8, 8, 64⟩,
  ⟨451, 128, 8, 8, 40⟩,
  ⟨451, 129, 6, 8, 62⟩,
  ⟨451, 130, 8, 8, 64⟩,
  ⟨451, 256, 8, 8, 40⟩,
  ⟨451, 258, 8, 8, 64⟩,
  ⟨451, 320, 8, 8, 64⟩,
  ⟨451, 322, 6, 8, 72⟩,
  ⟨452, 4, 8, 8, 32⟩,
  ⟨452, 64, 8, 8, 32⟩,
  ⟨452, 68, 8, 8, 48⟩,
  ⟨452, 128, 8, 8, 32⟩,
  ⟨452, 132, 8, 8, 48⟩,
  ⟨452, 256, 8, 8, 32⟩,
  ⟨452, 260, 8, 8, 48⟩,
  ⟨452, 320, 8, 8, 48⟩,
  ⟨452, 324, 8, 8, 48⟩,
  ⟨453, 1, 8, 6, 40⟩,
  ⟨453, 4, 8, 6, 38⟩,
  ⟨453, 5, 8, 8, 64⟩,
  ⟨453, 64, 8, 8, 40⟩,
  ⟨453, 65, 8, 8, 64⟩,
  ⟨453, 68, 8, 8, 64⟩,
  ⟨453, 69, 8, 8, 72⟩,
  ⟨453, 128, 8, 8, 40⟩,
  ⟨453, 129, 8, 8, 64⟩,
  ⟨453, 132, 8, 8, 64⟩,
  ⟨453, 133, 8, 8, 72⟩,
  ⟨453, 256, 8, 8, 40⟩,
  ⟨453, 260, 8, 8, 64⟩,
  ⟨453, 320, 6, 8, 64⟩,
  ⟨453, 324, 6, 8, 72⟩,
  ⟨454, 2, 8, 6, 40⟩,
  ⟨454, 4, 8, 8, 40⟩,
  ⟨454, 64, 8, 8, 40⟩,
  ⟨454, 66, 8, 8, 64⟩,
  ⟨454, 68, 8, 8, 64⟩,
  ⟨454, 128, 8, 8, 40⟩,
  ⟨454, 130, 6, 8, 62⟩,
  ⟨454, 132, 6, 8, 60⟩,
  ⟨454, 256, 8, 6, 40⟩,
  ⟨454, 258, 8, 8, 64⟩,
  ⟨454, 260, 8, 8, 64⟩,
  ⟨454, 320, 8, 8, 64⟩,
  ⟨454, 322, 8, 8, 72⟩,
  ⟨454, 324, 6, 8, 72⟩,
  ⟨455, 1, 6, 6, 44⟩,
  ⟨455, 2, 6, 6, 44⟩,
  ⟨455, 4, 6, 6, 44⟩,
  ⟨455, 5, 6, 8, 70⟩,
  ⟨455, 64, 6, 6, 44⟩,
  ⟨455, 65, 6, 8, 70⟩,
  ⟨455, 66, 6, 8, 70⟩,
  ⟨455, 68, 6, 6, 70⟩,
  ⟨455, 69, 6, 8, 84⟩,
  ⟨455, 128, 6, 6, 44⟩,
  ⟨455, 129, 6, 8, 68⟩,
  ⟨455, 130, 6, 8, 68⟩,
  ⟨455, 132, 6, 8, 70⟩,
  ⟨455, 133, 6, 8, 82⟩,
  ⟨455, 256, 6, 6, 44⟩,
  ⟨455, 258, 6, 8, 68⟩,
  ⟨455, 260, 6, 8, 70⟩,
  ⟨455, 320, 6, 8, 70⟩,
  ⟨455, 322, 6, 8, 82⟩,
  ⟨455, 324, 6, 8, 84⟩,
  ⟨456, 8, 8, 8, 32⟩,
  ⟨456, 64, 8, 8, 32⟩,
  ⟨456, 72, 8, 8, 48⟩,
  ⟨456, 128, 8, 8, 32⟩,
  ⟨456, 136, 8, 8, 48⟩,
  ⟨456, 256, 8, 8, 32⟩,
  ⟨456, 264, 8, 8, 48⟩,
  ⟨456, 320, 8, 8, 48⟩,
  ⟨456, 328, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range451Keys : erdos1011PriceS10A4L9Range451Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range451Domain 451 6 := by decide +kernel

theorem erdos1011PriceS10A4L9Range451Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range451Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range451 {R J : Nat}
    (hR : 451 ≤ R ∧ R < 457) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range451Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range451Keys erdos1011PriceS10A4L9Range451Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range451

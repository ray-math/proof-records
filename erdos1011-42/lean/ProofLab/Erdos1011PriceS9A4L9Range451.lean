import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range451Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range451Table : List Erdos1011PriceWitness := [
  ⟨451, 1, 6, 6, 30⟩,
  ⟨451, 2, 6, 4, 30⟩,
  ⟨451, 64, 6, 4, 30⟩,
  ⟨451, 65, 6, 6, 50⟩,
  ⟨451, 66, 6, 6, 48⟩,
  ⟨451, 128, 6, 6, 30⟩,
  ⟨451, 129, 4, 8, 50⟩,
  ⟨451, 130, 6, 6, 50⟩,
  ⟨451, 256, 6, 6, 30⟩,
  ⟨451, 258, 6, 6, 50⟩,
  ⟨451, 320, 6, 6, 50⟩,
  ⟨451, 322, 4, 8, 60⟩,
  ⟨452, 4, 6, 6, 30⟩,
  ⟨452, 64, 6, 6, 30⟩,
  ⟨452, 68, 6, 6, 44⟩,
  ⟨452, 128, 6, 8, 28⟩,
  ⟨452, 132, 6, 8, 42⟩,
  ⟨452, 256, 6, 6, 30⟩,
  ⟨452, 260, 6, 6, 42⟩,
  ⟨452, 320, 6, 8, 44⟩,
  ⟨452, 324, 6, 8, 46⟩,
  ⟨453, 1, 6, 4, 34⟩,
  ⟨453, 4, 6, 4, 32⟩,
  ⟨453, 5, 6, 6, 52⟩,
  ⟨453, 64, 6, 6, 34⟩,
  ⟨453, 65, 6, 6, 52⟩,
  ⟨453, 68, 6, 6, 52⟩,
  ⟨453, 69, 6, 6, 60⟩,
  ⟨453, 128, 6, 6, 34⟩,
  ⟨453, 129, 6, 6, 54⟩,
  ⟨453, 132, 6, 6, 52⟩,
  ⟨453, 133, 6, 8, 62⟩,
  ⟨453, 256, 6, 6, 34⟩,
  ⟨453, 260, 6, 6, 52⟩,
  ⟨453, 320, 4, 8, 54⟩,
  ⟨453, 324, 4, 8, 62⟩,
  ⟨454, 2, 6, 4, 32⟩,
  ⟨454, 4, 6, 6, 32⟩,
  ⟨454, 64, 6, 6, 32⟩,
  ⟨454, 66, 6, 6, 50⟩,
  ⟨454, 68, 6, 6, 52⟩,
  ⟨454, 128, 6, 6, 32⟩,
  ⟨454, 130, 4, 6, 50⟩,
  ⟨454, 132, 4, 8, 48⟩,
  ⟨454, 256, 6, 4, 32⟩,
  ⟨454, 258, 6, 6, 52⟩,
  ⟨454, 260, 6, 6, 50⟩,
  ⟨454, 320, 6, 6, 50⟩,
  ⟨454, 322, 6, 6, 62⟩,
  ⟨454, 324, 4, 6, 60⟩,
  ⟨455, 1, 4, 4, 32⟩,
  ⟨455, 2, 4, 4, 32⟩,
  ⟨455, 4, 4, 4, 32⟩,
  ⟨455, 5, 4, 6, 50⟩,
  ⟨455, 64, 4, 4, 32⟩,
  ⟨455, 65, 4, 6, 50⟩,
  ⟨455, 66, 4, 6, 50⟩,
  ⟨455, 68, 4, 4, 50⟩,
  ⟨455, 69, 4, 6, 62⟩,
  ⟨455, 128, 4, 4, 32⟩,
  ⟨455, 129, 4, 6, 50⟩,
  ⟨455, 130, 4, 6, 50⟩,
  ⟨455, 132, 4, 6, 50⟩,
  ⟨455, 133, 4, 6, 64⟩,
  ⟨455, 256, 4, 4, 32⟩,
  ⟨455, 258, 4, 6, 50⟩,
  ⟨455, 260, 4, 6, 50⟩,
  ⟨455, 320, 4, 6, 50⟩,
  ⟨455, 322, 4, 6, 64⟩,
  ⟨455, 324, 4, 6, 62⟩,
  ⟨456, 8, 6, 6, 30⟩,
  ⟨456, 64, 6, 6, 30⟩,
  ⟨456, 72, 6, 6, 42⟩,
  ⟨456, 128, 6, 8, 28⟩,
  ⟨456, 136, 6, 8, 42⟩,
  ⟨456, 256, 6, 6, 30⟩,
  ⟨456, 264, 6, 6, 44⟩,
  ⟨456, 320, 6, 8, 44⟩,
  ⟨456, 328, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range451Keys : erdos1011PriceS9A4L9Range451Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range451Domain 451 6 := by decide +kernel

theorem erdos1011PriceS9A4L9Range451Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range451Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range451 {R J : Nat}
    (hR : 451 ≤ R ∧ R < 457) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range451Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range451Keys erdos1011PriceS9A4L9Range451Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range451

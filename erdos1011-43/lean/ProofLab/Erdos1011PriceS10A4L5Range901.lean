import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range901Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range901Table : List Erdos1011PriceWitness := [
  ⟨901, 1, 8, 6, 40⟩,
  ⟨901, 4, 8, 6, 40⟩,
  ⟨901, 5, 8, 8, 64⟩,
  ⟨901, 128, 8, 8, 40⟩,
  ⟨901, 129, 8, 8, 64⟩,
  ⟨901, 132, 8, 8, 64⟩,
  ⟨901, 133, 8, 8, 72⟩,
  ⟨901, 256, 8, 8, 40⟩,
  ⟨901, 257, 8, 8, 64⟩,
  ⟨901, 260, 8, 8, 64⟩,
  ⟨901, 261, 8, 8, 72⟩,
  ⟨901, 384, 8, 8, 64⟩,
  ⟨901, 385, 8, 8, 72⟩,
  ⟨901, 388, 8, 8, 72⟩,
  ⟨901, 389, 8, 8, 64⟩,
  ⟨901, 512, 8, 8, 40⟩,
  ⟨901, 513, 8, 8, 64⟩,
  ⟨901, 516, 8, 8, 64⟩,
  ⟨901, 517, 8, 8, 72⟩,
  ⟨901, 640, 8, 8, 64⟩,
  ⟨901, 641, 8, 8, 72⟩,
  ⟨901, 644, 8, 8, 72⟩,
  ⟨901, 645, 8, 8, 64⟩,
  ⟨901, 768, 8, 8, 64⟩,
  ⟨901, 769, 8, 8, 72⟩,
  ⟨901, 772, 8, 8, 72⟩,
  ⟨901, 773, 8, 8, 64⟩,
  ⟨901, 896, 6, 8, 64⟩,
  ⟨901, 897, 4, 8, 58⟩,
  ⟨901, 900, 4, 8, 58⟩,
  ⟨902, 2, 8, 8, 40⟩,
  ⟨902, 4, 8, 8, 40⟩,
  ⟨902, 128, 8, 8, 40⟩,
  ⟨902, 130, 8, 8, 64⟩,
  ⟨902, 132, 8, 8, 64⟩,
  ⟨902, 256, 8, 8, 40⟩,
  ⟨902, 258, 8, 8, 64⟩,
  ⟨902, 260, 8, 8, 64⟩,
  ⟨902, 384, 8, 8, 64⟩,
  ⟨902, 386, 8, 8, 72⟩,
  ⟨902, 388, 8, 8, 72⟩,
  ⟨902, 512, 8, 8, 40⟩,
  ⟨902, 514, 8, 8, 64⟩,
  ⟨902, 516, 8, 8, 64⟩,
  ⟨902, 640, 8, 8, 64⟩,
  ⟨902, 642, 8, 8, 72⟩,
  ⟨902, 644, 8, 8, 72⟩,
  ⟨902, 768, 8, 8, 64⟩,
  ⟨902, 770, 8, 8, 72⟩,
  ⟨902, 772, 8, 8, 72⟩,
  ⟨902, 896, 6, 8, 68⟩,
  ⟨902, 898, 6, 8, 60⟩,
  ⟨902, 900, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range901Keys : erdos1011PriceS10A4L5Range901Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range901Domain 901 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range901Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range901Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range901 {R J : Nat}
    (hR : 901 ≤ R ∧ R < 903) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range901Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range901Keys erdos1011PriceS10A4L5Range901Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range901

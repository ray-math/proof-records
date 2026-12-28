import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range689Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range689Table : List Erdos1011PriceWitness := [
  ⟨689, 1, 8, 8, 40⟩,
  ⟨689, 16, 8, 8, 40⟩,
  ⟨689, 32, 8, 8, 40⟩,
  ⟨689, 33, 8, 8, 64⟩,
  ⟨689, 48, 8, 8, 64⟩,
  ⟨689, 128, 8, 8, 40⟩,
  ⟨689, 129, 8, 8, 64⟩,
  ⟨689, 144, 8, 8, 64⟩,
  ⟨689, 160, 8, 8, 64⟩,
  ⟨689, 161, 8, 8, 72⟩,
  ⟨689, 176, 8, 8, 72⟩,
  ⟨689, 512, 8, 8, 40⟩,
  ⟨689, 513, 8, 8, 64⟩,
  ⟨689, 528, 8, 8, 64⟩,
  ⟨689, 544, 8, 8, 64⟩,
  ⟨689, 545, 8, 8, 72⟩,
  ⟨689, 560, 8, 8, 72⟩,
  ⟨689, 640, 8, 8, 64⟩,
  ⟨689, 641, 8, 8, 72⟩,
  ⟨689, 656, 8, 8, 72⟩,
  ⟨689, 672, 6, 8, 68⟩,
  ⟨689, 673, 6, 8, 60⟩,
  ⟨689, 688, 6, 8, 60⟩,
  ⟨690, 2, 8, 6, 40⟩,
  ⟨690, 16, 8, 6, 40⟩,
  ⟨690, 18, 8, 8, 64⟩,
  ⟨690, 32, 8, 8, 40⟩,
  ⟨690, 34, 8, 8, 64⟩,
  ⟨690, 48, 8, 8, 64⟩,
  ⟨690, 50, 8, 8, 72⟩,
  ⟨690, 128, 8, 8, 40⟩,
  ⟨690, 130, 8, 8, 64⟩,
  ⟨690, 144, 8, 8, 64⟩,
  ⟨690, 146, 8, 8, 72⟩,
  ⟨690, 160, 8, 8, 64⟩,
  ⟨690, 162, 8, 8, 72⟩,
  ⟨690, 176, 8, 8, 72⟩,
  ⟨690, 178, 8, 8, 64⟩,
  ⟨690, 512, 8, 8, 40⟩,
  ⟨690, 514, 8, 8, 64⟩,
  ⟨690, 528, 8, 8, 64⟩,
  ⟨690, 530, 8, 8, 72⟩,
  ⟨690, 544, 8, 8, 64⟩,
  ⟨690, 546, 8, 8, 72⟩,
  ⟨690, 560, 8, 8, 72⟩,
  ⟨690, 562, 8, 8, 64⟩,
  ⟨690, 640, 8, 8, 64⟩,
  ⟨690, 642, 8, 8, 72⟩,
  ⟨690, 656, 8, 8, 72⟩,
  ⟨690, 658, 8, 8, 64⟩,
  ⟨690, 672, 6, 8, 64⟩,
  ⟨690, 674, 4, 8, 58⟩,
  ⟨690, 688, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range689Keys : erdos1011PriceS10A4L5Range689Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range689Domain 689 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range689Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range689Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range689 {R J : Nat}
    (hR : 689 ≤ R ∧ R < 691) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range689Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range689Keys erdos1011PriceS10A4L5Range689Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range689

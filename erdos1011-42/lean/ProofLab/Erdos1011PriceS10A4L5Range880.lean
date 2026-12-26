import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range880Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range880Table : List Erdos1011PriceWitness := [
  ⟨880, 16, 8, 6, 38⟩,
  ⟨880, 32, 8, 8, 40⟩,
  ⟨880, 48, 8, 8, 64⟩,
  ⟨880, 64, 8, 8, 40⟩,
  ⟨880, 80, 8, 8, 64⟩,
  ⟨880, 96, 6, 8, 64⟩,
  ⟨880, 112, 6, 8, 72⟩,
  ⟨880, 256, 8, 8, 40⟩,
  ⟨880, 272, 8, 8, 64⟩,
  ⟨880, 288, 6, 8, 64⟩,
  ⟨880, 304, 6, 8, 72⟩,
  ⟨880, 320, 6, 8, 64⟩,
  ⟨880, 336, 6, 8, 72⟩,
  ⟨880, 352, 6, 8, 66⟩,
  ⟨880, 368, 6, 8, 62⟩,
  ⟨880, 512, 8, 8, 40⟩,
  ⟨880, 528, 8, 8, 64⟩,
  ⟨880, 544, 6, 8, 64⟩,
  ⟨880, 560, 6, 8, 72⟩,
  ⟨880, 576, 6, 8, 64⟩,
  ⟨880, 592, 6, 8, 72⟩,
  ⟨880, 608, 6, 8, 66⟩,
  ⟨880, 624, 6, 8, 62⟩,
  ⟨880, 768, 6, 8, 64⟩,
  ⟨880, 784, 6, 8, 72⟩,
  ⟨880, 800, 6, 8, 66⟩,
  ⟨880, 816, 6, 8, 62⟩,
  ⟨880, 832, 6, 8, 66⟩,
  ⟨880, 848, 6, 8, 62⟩,
  ⟨880, 864, 4, 8, 52⟩,
  ⟨881, 1, 6, 6, 44⟩,
  ⟨881, 16, 6, 6, 44⟩,
  ⟨881, 32, 6, 6, 44⟩,
  ⟨881, 33, 6, 8, 70⟩,
  ⟨881, 48, 6, 8, 70⟩,
  ⟨881, 64, 6, 6, 44⟩,
  ⟨881, 65, 6, 8, 70⟩,
  ⟨881, 80, 6, 8, 70⟩,
  ⟨881, 96, 6, 8, 68⟩,
  ⟨881, 97, 6, 8, 82⟩,
  ⟨881, 112, 6, 8, 82⟩,
  ⟨881, 256, 6, 6, 44⟩,
  ⟨881, 257, 6, 8, 70⟩,
  ⟨881, 272, 6, 8, 70⟩,
  ⟨881, 288, 6, 8, 68⟩,
  ⟨881, 289, 6, 8, 82⟩,
  ⟨881, 304, 6, 8, 82⟩,
  ⟨881, 320, 6, 8, 68⟩,
  ⟨881, 321, 6, 8, 82⟩,
  ⟨881, 336, 6, 8, 82⟩,
  ⟨881, 352, 4, 8, 80⟩,
  ⟨881, 353, 4, 8, 80⟩,
  ⟨881, 368, 4, 8, 80⟩,
  ⟨881, 512, 6, 6, 44⟩,
  ⟨881, 513, 6, 8, 70⟩,
  ⟨881, 528, 6, 8, 70⟩,
  ⟨881, 544, 6, 8, 68⟩,
  ⟨881, 545, 6, 8, 82⟩,
  ⟨881, 560, 6, 8, 82⟩,
  ⟨881, 576, 6, 8, 68⟩,
  ⟨881, 577, 6, 8, 82⟩,
  ⟨881, 592, 6, 8, 82⟩,
  ⟨881, 608, 4, 8, 80⟩,
  ⟨881, 609, 4, 8, 80⟩,
  ⟨881, 624, 4, 8, 80⟩,
  ⟨881, 768, 6, 8, 68⟩,
  ⟨881, 769, 6, 8, 82⟩,
  ⟨881, 784, 6, 8, 82⟩,
  ⟨881, 800, 4, 8, 80⟩,
  ⟨881, 801, 4, 8, 80⟩,
  ⟨881, 816, 4, 8, 80⟩,
  ⟨881, 832, 4, 8, 80⟩,
  ⟨881, 833, 4, 8, 80⟩,
  ⟨881, 848, 4, 8, 80⟩,
  ⟨881, 864, 4, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range880Keys : erdos1011PriceS10A4L5Range880Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range880Domain 880 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range880Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range880Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range880 {R J : Nat}
    (hR : 880 ≤ R ∧ R < 882) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range880Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range880Keys erdos1011PriceS10A4L5Range880Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range880

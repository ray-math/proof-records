import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range880Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range880Table : List Erdos1011PriceWitness := [
  ⟨880, 16, 8, 6, 40⟩,
  ⟨880, 32, 6, 8, 40⟩,
  ⟨880, 64, 8, 6, 38⟩,
  ⟨880, 80, 6, 6, 64⟩,
  ⟨880, 256, 8, 4, 38⟩,
  ⟨880, 272, 6, 6, 62⟩,
  ⟨880, 288, 6, 8, 60⟩,
  ⟨880, 320, 8, 6, 62⟩,
  ⟨880, 336, 6, 8, 72⟩,
  ⟨880, 512, 6, 8, 40⟩,
  ⟨880, 528, 6, 8, 60⟩,
  ⟨880, 544, 6, 10, 58⟩,
  ⟨880, 576, 6, 8, 60⟩,
  ⟨880, 592, 6, 8, 70⟩,
  ⟨880, 768, 6, 8, 60⟩,
  ⟨880, 784, 6, 8, 68⟩,
  ⟨880, 800, 6, 10, 68⟩,
  ⟨880, 832, 6, 8, 70⟩,
  ⟨880, 848, 6, 10, 70⟩,
  ⟨881, 1, 6, 6, 40⟩,
  ⟨881, 16, 6, 6, 40⟩,
  ⟨881, 17, 6, 6, 66⟩,
  ⟨881, 32, 6, 6, 40⟩,
  ⟨881, 33, 6, 8, 66⟩,
  ⟨881, 64, 6, 4, 40⟩,
  ⟨881, 65, 6, 6, 64⟩,
  ⟨881, 80, 6, 6, 64⟩,
  ⟨881, 81, 6, 6, 80⟩,
  ⟨881, 256, 6, 4, 40⟩,
  ⟨881, 272, 6, 6, 64⟩,
  ⟨881, 288, 6, 6, 66⟩,
  ⟨881, 320, 6, 6, 66⟩,
  ⟨881, 336, 6, 6, 82⟩,
  ⟨881, 512, 6, 6, 40⟩,
  ⟨881, 513, 6, 8, 66⟩,
  ⟨881, 528, 6, 8, 66⟩,
  ⟨881, 529, 4, 8, 78⟩,
  ⟨881, 544, 4, 8, 62⟩,
  ⟨881, 545, 4, 8, 74⟩,
  ⟨881, 576, 6, 6, 66⟩,
  ⟨881, 577, 4, 8, 78⟩,
  ⟨881, 592, 4, 8, 78⟩,
  ⟨881, 593, 4, 8, 82⟩,
  ⟨881, 768, 6, 6, 66⟩,
  ⟨881, 784, 4, 8, 78⟩,
  ⟨881, 800, 4, 8, 74⟩,
  ⟨881, 832, 4, 8, 82⟩,
  ⟨881, 848, 4, 8, 86⟩]

theorem erdos1011PriceS10A5L9Range880Keys : erdos1011PriceS10A5L9Range880Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range880Domain 880 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range880Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range880Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range880 {R J : Nat}
    (hR : 880 ≤ R ∧ R < 882) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range880Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range880Keys erdos1011PriceS10A5L9Range880Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range880

import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange880Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange880Table : List Erdos1011PriceWitness := [
  ⟨880, 16, 8, 6, 40⟩,
  ⟨880, 32, 8, 8, 40⟩,
  ⟨880, 64, 8, 6, 40⟩,
  ⟨880, 80, 8, 8, 64⟩,
  ⟨880, 256, 8, 8, 40⟩,
  ⟨880, 272, 8, 8, 66⟩,
  ⟨880, 288, 6, 10, 66⟩,
  ⟨880, 320, 8, 8, 66⟩,
  ⟨880, 336, 6, 10, 78⟩,
  ⟨880, 512, 8, 8, 40⟩,
  ⟨880, 528, 8, 8, 66⟩,
  ⟨880, 544, 6, 10, 66⟩,
  ⟨880, 576, 8, 8, 66⟩,
  ⟨880, 592, 6, 10, 78⟩,
  ⟨880, 768, 6, 10, 66⟩,
  ⟨880, 784, 6, 10, 76⟩,
  ⟨880, 800, 6, 10, 76⟩,
  ⟨880, 832, 6, 10, 76⟩,
  ⟨880, 848, 6, 10, 78⟩,
  ⟨881, 1, 6, 6, 44⟩,
  ⟨881, 16, 6, 6, 44⟩,
  ⟨881, 17, 6, 6, 70⟩,
  ⟨881, 32, 6, 6, 44⟩,
  ⟨881, 33, 6, 8, 70⟩,
  ⟨881, 64, 6, 6, 44⟩,
  ⟨881, 80, 6, 8, 70⟩,
  ⟨881, 256, 6, 6, 44⟩,
  ⟨881, 257, 6, 8, 70⟩,
  ⟨881, 272, 6, 8, 70⟩,
  ⟨881, 273, 6, 8, 86⟩,
  ⟨881, 288, 6, 8, 70⟩,
  ⟨881, 289, 6, 8, 88⟩,
  ⟨881, 320, 6, 8, 70⟩,
  ⟨881, 336, 6, 8, 88⟩,
  ⟨881, 512, 6, 6, 44⟩,
  ⟨881, 513, 6, 8, 70⟩,
  ⟨881, 528, 6, 8, 70⟩,
  ⟨881, 529, 6, 8, 86⟩,
  ⟨881, 544, 6, 8, 70⟩,
  ⟨881, 545, 6, 8, 88⟩,
  ⟨881, 576, 6, 8, 70⟩,
  ⟨881, 592, 6, 8, 88⟩,
  ⟨881, 768, 6, 8, 70⟩,
  ⟨881, 769, 6, 8, 88⟩,
  ⟨881, 784, 6, 8, 88⟩,
  ⟨881, 785, 6, 10, 94⟩,
  ⟨881, 800, 4, 10, 88⟩,
  ⟨881, 801, 4, 10, 94⟩,
  ⟨881, 832, 4, 10, 88⟩,
  ⟨881, 848, 4, 10, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange880Keys : erdos1011PriceS10A6L7EdgeRange880Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange880Domain 880 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange880Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange880Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange880 {R J : Nat}
    (hR : 880 ≤ R ∧ R < 882) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange880Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange880Keys erdos1011PriceS10A6L7EdgeRange880Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange880

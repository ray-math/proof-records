import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange880Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange880Table : List Erdos1011PriceWitness := [
  ⟨880, 16, 8, 6, 38⟩,
  ⟨880, 32, 8, 8, 40⟩,
  ⟨880, 48, 8, 8, 64⟩,
  ⟨880, 64, 8, 8, 40⟩,
  ⟨880, 80, 8, 8, 64⟩,
  ⟨880, 96, 6, 10, 68⟩,
  ⟨880, 112, 6, 10, 78⟩,
  ⟨880, 256, 8, 8, 40⟩,
  ⟨880, 272, 8, 8, 64⟩,
  ⟨880, 288, 6, 10, 68⟩,
  ⟨880, 304, 6, 10, 78⟩,
  ⟨880, 320, 6, 10, 68⟩,
  ⟨880, 336, 6, 10, 78⟩,
  ⟨880, 352, 6, 10, 78⟩,
  ⟨880, 368, 6, 12, 78⟩,
  ⟨880, 512, 8, 8, 40⟩,
  ⟨880, 528, 8, 8, 64⟩,
  ⟨880, 544, 6, 10, 68⟩,
  ⟨880, 560, 6, 10, 78⟩,
  ⟨880, 576, 6, 10, 68⟩,
  ⟨880, 592, 6, 10, 78⟩,
  ⟨880, 608, 6, 10, 78⟩,
  ⟨880, 624, 6, 12, 78⟩,
  ⟨880, 768, 6, 10, 68⟩,
  ⟨880, 784, 6, 10, 78⟩,
  ⟨880, 800, 6, 10, 78⟩,
  ⟨880, 816, 6, 12, 78⟩,
  ⟨880, 832, 6, 10, 78⟩,
  ⟨880, 848, 6, 12, 78⟩,
  ⟨880, 864, 4, 12, 74⟩,
  ⟨880, 880, 0, 12, 70⟩,
  ⟨881, 1, 6, 6, 44⟩,
  ⟨881, 16, 6, 6, 44⟩,
  ⟨881, 32, 6, 6, 44⟩,
  ⟨881, 33, 6, 8, 70⟩,
  ⟨881, 48, 6, 8, 70⟩,
  ⟨881, 64, 6, 6, 44⟩,
  ⟨881, 65, 6, 8, 70⟩,
  ⟨881, 80, 6, 8, 70⟩,
  ⟨881, 96, 6, 8, 70⟩,
  ⟨881, 97, 6, 8, 88⟩,
  ⟨881, 112, 6, 8, 88⟩,
  ⟨881, 256, 6, 6, 44⟩,
  ⟨881, 257, 6, 8, 70⟩,
  ⟨881, 272, 6, 8, 70⟩,
  ⟨881, 288, 6, 8, 70⟩,
  ⟨881, 289, 6, 8, 88⟩,
  ⟨881, 304, 6, 8, 88⟩,
  ⟨881, 320, 6, 8, 70⟩,
  ⟨881, 321, 6, 8, 88⟩,
  ⟨881, 336, 6, 8, 88⟩,
  ⟨881, 352, 4, 10, 88⟩,
  ⟨881, 353, 4, 10, 94⟩,
  ⟨881, 368, 4, 10, 94⟩,
  ⟨881, 512, 6, 6, 44⟩,
  ⟨881, 513, 6, 8, 70⟩,
  ⟨881, 528, 6, 8, 70⟩,
  ⟨881, 544, 6, 8, 70⟩,
  ⟨881, 545, 6, 8, 88⟩,
  ⟨881, 560, 6, 8, 88⟩,
  ⟨881, 576, 6, 8, 70⟩,
  ⟨881, 577, 6, 8, 88⟩,
  ⟨881, 592, 6, 8, 88⟩,
  ⟨881, 608, 4, 10, 88⟩,
  ⟨881, 609, 4, 10, 94⟩,
  ⟨881, 624, 4, 10, 94⟩,
  ⟨881, 768, 6, 8, 70⟩,
  ⟨881, 769, 6, 8, 88⟩,
  ⟨881, 784, 6, 8, 88⟩,
  ⟨881, 800, 4, 10, 88⟩,
  ⟨881, 801, 4, 10, 94⟩,
  ⟨881, 816, 4, 10, 94⟩,
  ⟨881, 832, 4, 10, 88⟩,
  ⟨881, 833, 4, 10, 94⟩,
  ⟨881, 848, 4, 10, 94⟩,
  ⟨881, 864, 4, 12, 90⟩,
  ⟨881, 865, 2, 12, 90⟩,
  ⟨881, 880, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange880Keys : erdos1011PriceS10A7L5EdgeRange880Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange880Domain 880 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange880Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange880Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange880 {R J : Nat}
    (hR : 880 ≤ R ∧ R < 882) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange880Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange880Keys erdos1011PriceS10A7L5EdgeRange880Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange880

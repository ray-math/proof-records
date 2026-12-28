import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange358Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange358Table : List Erdos1011PriceWitness := [
  ⟨358, 2, 8, 8, 46⟩,
  ⟨358, 4, 8, 8, 46⟩,
  ⟨358, 32, 8, 8, 46⟩,
  ⟨358, 34, 8, 10, 72⟩,
  ⟨358, 36, 8, 10, 72⟩,
  ⟨358, 64, 8, 8, 46⟩,
  ⟨358, 66, 8, 10, 72⟩,
  ⟨358, 68, 8, 10, 72⟩,
  ⟨358, 96, 8, 10, 72⟩,
  ⟨358, 98, 8, 10, 86⟩,
  ⟨358, 100, 8, 10, 86⟩,
  ⟨358, 256, 8, 8, 46⟩,
  ⟨358, 258, 8, 10, 72⟩,
  ⟨358, 260, 8, 10, 72⟩,
  ⟨358, 288, 8, 10, 72⟩,
  ⟨358, 290, 8, 10, 86⟩,
  ⟨358, 292, 8, 10, 86⟩,
  ⟨358, 320, 8, 10, 72⟩,
  ⟨358, 322, 8, 10, 86⟩,
  ⟨358, 324, 8, 10, 86⟩,
  ⟨358, 352, 6, 12, 82⟩,
  ⟨358, 354, 6, 12, 82⟩,
  ⟨358, 356, 6, 12, 82⟩,
  ⟨359, 1, 8, 6, 48⟩,
  ⟨359, 2, 8, 8, 48⟩,
  ⟨359, 4, 8, 6, 48⟩,
  ⟨359, 5, 6, 8, 80⟩,
  ⟨359, 32, 8, 8, 48⟩,
  ⟨359, 33, 6, 8, 80⟩,
  ⟨359, 34, 6, 8, 80⟩,
  ⟨359, 36, 6, 8, 80⟩,
  ⟨359, 37, 6, 8, 96⟩,
  ⟨359, 64, 8, 8, 48⟩,
  ⟨359, 65, 6, 8, 80⟩,
  ⟨359, 66, 6, 8, 80⟩,
  ⟨359, 68, 6, 8, 80⟩,
  ⟨359, 69, 6, 8, 96⟩,
  ⟨359, 96, 6, 8, 80⟩,
  ⟨359, 97, 6, 10, 96⟩,
  ⟨359, 98, 6, 10, 96⟩,
  ⟨359, 100, 6, 10, 96⟩,
  ⟨359, 101, 6, 10, 102⟩,
  ⟨359, 256, 8, 8, 48⟩,
  ⟨359, 257, 6, 8, 80⟩,
  ⟨359, 258, 6, 8, 80⟩,
  ⟨359, 260, 6, 8, 80⟩,
  ⟨359, 261, 6, 8, 96⟩,
  ⟨359, 288, 6, 8, 80⟩,
  ⟨359, 289, 6, 10, 96⟩,
  ⟨359, 290, 6, 10, 96⟩,
  ⟨359, 292, 6, 10, 96⟩,
  ⟨359, 293, 6, 10, 102⟩,
  ⟨359, 320, 6, 8, 80⟩,
  ⟨359, 321, 6, 10, 96⟩,
  ⟨359, 322, 6, 10, 96⟩,
  ⟨359, 324, 6, 10, 96⟩,
  ⟨359, 325, 6, 10, 102⟩,
  ⟨359, 352, 6, 10, 96⟩,
  ⟨359, 353, 6, 12, 104⟩,
  ⟨359, 354, 4, 12, 104⟩,
  ⟨359, 356, 6, 12, 104⟩,
  ⟨359, 357, 6, 12, 100⟩,
  ⟨360, 8, 10, 8, 38⟩,
  ⟨360, 32, 10, 10, 40⟩,
  ⟨360, 40, 10, 10, 60⟩,
  ⟨360, 64, 10, 10, 40⟩,
  ⟨360, 72, 10, 10, 60⟩,
  ⟨360, 96, 8, 12, 62⟩,
  ⟨360, 104, 8, 12, 66⟩,
  ⟨360, 256, 10, 10, 40⟩,
  ⟨360, 264, 10, 10, 60⟩,
  ⟨360, 288, 8, 12, 62⟩,
  ⟨360, 296, 8, 12, 66⟩,
  ⟨360, 320, 8, 12, 62⟩,
  ⟨360, 328, 8, 12, 66⟩,
  ⟨360, 352, 6, 12, 64⟩,
  ⟨360, 360, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange358Keys : erdos1011PriceS10A7L5EdgeRange358Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange358Domain 358 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange358Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange358Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange358 {R J : Nat}
    (hR : 358 ≤ R ∧ R < 361) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange358Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange358Keys erdos1011PriceS10A7L5EdgeRange358Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange358

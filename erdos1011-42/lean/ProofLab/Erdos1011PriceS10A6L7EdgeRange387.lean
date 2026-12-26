import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange387Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange387Table : List Erdos1011PriceWitness := [
  ⟨387, 1, 8, 8, 36⟩,
  ⟨387, 2, 8, 8, 36⟩,
  ⟨387, 128, 8, 8, 36⟩,
  ⟨387, 129, 8, 10, 54⟩,
  ⟨387, 130, 8, 10, 54⟩,
  ⟨387, 256, 8, 8, 36⟩,
  ⟨387, 257, 8, 10, 54⟩,
  ⟨387, 258, 8, 10, 54⟩,
  ⟨387, 384, 8, 10, 54⟩,
  ⟨387, 385, 6, 12, 60⟩,
  ⟨387, 386, 6, 12, 60⟩,
  ⟨388, 4, 10, 8, 28⟩,
  ⟨388, 128, 10, 10, 30⟩,
  ⟨388, 132, 10, 10, 40⟩,
  ⟨388, 256, 10, 10, 30⟩,
  ⟨388, 260, 10, 10, 40⟩,
  ⟨388, 384, 8, 12, 40⟩,
  ⟨388, 388, 0, 12, 36⟩,
  ⟨389, 1, 10, 6, 38⟩,
  ⟨389, 4, 10, 6, 38⟩,
  ⟨389, 5, 10, 8, 56⟩,
  ⟨389, 128, 8, 10, 40⟩,
  ⟨389, 129, 8, 10, 58⟩,
  ⟨389, 132, 8, 10, 58⟩,
  ⟨389, 133, 8, 10, 60⟩,
  ⟨389, 256, 8, 10, 40⟩,
  ⟨389, 257, 8, 10, 58⟩,
  ⟨389, 260, 8, 10, 58⟩,
  ⟨389, 261, 8, 10, 60⟩,
  ⟨389, 384, 6, 12, 52⟩,
  ⟨389, 385, 6, 12, 56⟩,
  ⟨389, 388, 6, 12, 56⟩,
  ⟨389, 389, 0, 12, 48⟩,
  ⟨390, 2, 8, 8, 36⟩,
  ⟨390, 4, 8, 8, 36⟩,
  ⟨390, 128, 8, 8, 36⟩,
  ⟨390, 130, 8, 10, 54⟩,
  ⟨390, 132, 8, 10, 54⟩,
  ⟨390, 256, 8, 8, 36⟩,
  ⟨390, 258, 8, 10, 54⟩,
  ⟨390, 260, 8, 10, 54⟩,
  ⟨390, 384, 8, 10, 54⟩,
  ⟨390, 386, 6, 12, 60⟩,
  ⟨390, 388, 6, 12, 60⟩,
  ⟨391, 1, 8, 6, 40⟩,
  ⟨391, 2, 8, 8, 40⟩,
  ⟨391, 4, 8, 6, 40⟩,
  ⟨391, 5, 8, 8, 64⟩,
  ⟨391, 128, 8, 8, 40⟩,
  ⟨391, 129, 8, 8, 66⟩,
  ⟨391, 130, 6, 10, 66⟩,
  ⟨391, 132, 8, 8, 66⟩,
  ⟨391, 133, 6, 10, 78⟩,
  ⟨391, 256, 8, 8, 40⟩,
  ⟨391, 257, 8, 8, 66⟩,
  ⟨391, 258, 6, 10, 66⟩,
  ⟨391, 260, 8, 8, 66⟩,
  ⟨391, 261, 6, 10, 78⟩,
  ⟨391, 384, 6, 10, 66⟩,
  ⟨391, 385, 6, 10, 76⟩,
  ⟨391, 386, 6, 10, 76⟩,
  ⟨391, 388, 6, 10, 76⟩,
  ⟨391, 389, 6, 10, 78⟩,
  ⟨392, 8, 10, 8, 28⟩,
  ⟨392, 128, 10, 10, 30⟩,
  ⟨392, 136, 10, 10, 40⟩,
  ⟨392, 256, 10, 10, 30⟩,
  ⟨392, 264, 10, 10, 40⟩,
  ⟨392, 384, 8, 12, 40⟩,
  ⟨392, 392, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L7EdgeRange387Keys : erdos1011PriceS10A6L7EdgeRange387Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange387Domain 387 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange387Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange387Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange387 {R J : Nat}
    (hR : 387 ≤ R ∧ R < 393) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange387Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange387Keys erdos1011PriceS10A6L7EdgeRange387Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange387

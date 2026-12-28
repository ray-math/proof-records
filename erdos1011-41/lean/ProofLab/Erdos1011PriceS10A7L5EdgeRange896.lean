import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange896Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange896Table : List Erdos1011PriceWitness := [
  ⟨896, 128, 10, 10, 30⟩,
  ⟨896, 256, 10, 10, 30⟩,
  ⟨896, 384, 10, 12, 44⟩,
  ⟨896, 512, 10, 10, 30⟩,
  ⟨896, 640, 10, 12, 44⟩,
  ⟨896, 768, 10, 12, 44⟩,
  ⟨896, 896, 0, 14, 42⟩,
  ⟨897, 1, 10, 8, 38⟩,
  ⟨897, 128, 10, 10, 40⟩,
  ⟨897, 129, 10, 10, 60⟩,
  ⟨897, 256, 10, 10, 40⟩,
  ⟨897, 257, 10, 10, 60⟩,
  ⟨897, 384, 8, 12, 62⟩,
  ⟨897, 385, 8, 12, 66⟩,
  ⟨897, 512, 10, 10, 40⟩,
  ⟨897, 513, 10, 10, 60⟩,
  ⟨897, 640, 8, 12, 62⟩,
  ⟨897, 641, 8, 12, 66⟩,
  ⟨897, 768, 8, 12, 62⟩,
  ⟨897, 769, 8, 12, 66⟩,
  ⟨897, 896, 6, 12, 64⟩,
  ⟨897, 897, 0, 14, 56⟩,
  ⟨898, 2, 10, 8, 38⟩,
  ⟨898, 128, 10, 10, 40⟩,
  ⟨898, 130, 10, 10, 60⟩,
  ⟨898, 256, 10, 10, 40⟩,
  ⟨898, 258, 10, 10, 60⟩,
  ⟨898, 384, 8, 12, 62⟩,
  ⟨898, 386, 8, 12, 66⟩,
  ⟨898, 512, 10, 10, 40⟩,
  ⟨898, 514, 10, 10, 60⟩,
  ⟨898, 640, 8, 12, 62⟩,
  ⟨898, 642, 8, 12, 66⟩,
  ⟨898, 768, 8, 12, 62⟩,
  ⟨898, 770, 8, 12, 66⟩,
  ⟨898, 896, 6, 12, 64⟩,
  ⟨898, 898, 0, 14, 56⟩,
  ⟨899, 1, 8, 8, 46⟩,
  ⟨899, 2, 8, 8, 46⟩,
  ⟨899, 128, 8, 8, 46⟩,
  ⟨899, 129, 8, 10, 72⟩,
  ⟨899, 130, 8, 10, 72⟩,
  ⟨899, 256, 8, 8, 46⟩,
  ⟨899, 257, 8, 10, 72⟩,
  ⟨899, 258, 8, 10, 72⟩,
  ⟨899, 384, 8, 10, 72⟩,
  ⟨899, 385, 8, 10, 86⟩,
  ⟨899, 386, 8, 10, 86⟩,
  ⟨899, 512, 8, 8, 46⟩,
  ⟨899, 513, 8, 10, 72⟩,
  ⟨899, 514, 8, 10, 72⟩,
  ⟨899, 640, 8, 10, 72⟩,
  ⟨899, 641, 8, 10, 86⟩,
  ⟨899, 642, 8, 10, 86⟩,
  ⟨899, 768, 8, 10, 72⟩,
  ⟨899, 769, 8, 10, 86⟩,
  ⟨899, 770, 8, 10, 86⟩,
  ⟨899, 896, 6, 12, 82⟩,
  ⟨899, 897, 6, 12, 82⟩,
  ⟨899, 898, 6, 12, 82⟩,
  ⟨900, 4, 10, 8, 38⟩,
  ⟨900, 128, 10, 10, 40⟩,
  ⟨900, 132, 10, 10, 60⟩,
  ⟨900, 256, 10, 10, 40⟩,
  ⟨900, 260, 10, 10, 60⟩,
  ⟨900, 384, 8, 12, 62⟩,
  ⟨900, 388, 8, 12, 66⟩,
  ⟨900, 512, 10, 10, 40⟩,
  ⟨900, 516, 10, 10, 60⟩,
  ⟨900, 640, 8, 12, 62⟩,
  ⟨900, 644, 8, 12, 66⟩,
  ⟨900, 768, 8, 12, 62⟩,
  ⟨900, 772, 8, 12, 66⟩,
  ⟨900, 896, 6, 12, 64⟩,
  ⟨900, 900, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange896Keys : erdos1011PriceS10A7L5EdgeRange896Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange896Domain 896 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange896Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange896Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange896 {R J : Nat}
    (hR : 896 ≤ R ∧ R < 901) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange896Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange896Keys erdos1011PriceS10A7L5EdgeRange896Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange896

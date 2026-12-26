import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range433Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range433Table : List Erdos1011PriceWitness := [
  ⟨433, 1, 8, 8, 40⟩,
  ⟨433, 16, 8, 8, 40⟩,
  ⟨433, 32, 8, 8, 40⟩,
  ⟨433, 33, 8, 8, 64⟩,
  ⟨433, 48, 8, 8, 64⟩,
  ⟨433, 128, 8, 8, 40⟩,
  ⟨433, 129, 8, 8, 64⟩,
  ⟨433, 144, 8, 8, 64⟩,
  ⟨433, 160, 8, 8, 64⟩,
  ⟨433, 161, 8, 8, 72⟩,
  ⟨433, 176, 8, 8, 72⟩,
  ⟨433, 256, 8, 8, 40⟩,
  ⟨433, 257, 8, 8, 64⟩,
  ⟨433, 272, 8, 8, 64⟩,
  ⟨433, 288, 8, 8, 64⟩,
  ⟨433, 289, 8, 8, 72⟩,
  ⟨433, 304, 8, 8, 72⟩,
  ⟨433, 384, 8, 8, 64⟩,
  ⟨433, 385, 8, 8, 72⟩,
  ⟨433, 400, 8, 8, 72⟩,
  ⟨433, 416, 6, 8, 68⟩,
  ⟨433, 417, 6, 8, 60⟩,
  ⟨433, 432, 6, 8, 60⟩,
  ⟨434, 2, 8, 6, 40⟩,
  ⟨434, 16, 8, 6, 40⟩,
  ⟨434, 18, 8, 8, 64⟩,
  ⟨434, 32, 8, 8, 40⟩,
  ⟨434, 34, 8, 8, 64⟩,
  ⟨434, 48, 8, 8, 64⟩,
  ⟨434, 50, 8, 8, 72⟩,
  ⟨434, 128, 8, 8, 40⟩,
  ⟨434, 130, 8, 8, 64⟩,
  ⟨434, 144, 8, 8, 64⟩,
  ⟨434, 146, 8, 8, 72⟩,
  ⟨434, 160, 8, 8, 64⟩,
  ⟨434, 162, 8, 8, 72⟩,
  ⟨434, 176, 8, 8, 72⟩,
  ⟨434, 178, 8, 8, 64⟩,
  ⟨434, 256, 8, 8, 40⟩,
  ⟨434, 258, 8, 8, 64⟩,
  ⟨434, 272, 8, 8, 64⟩,
  ⟨434, 274, 8, 8, 72⟩,
  ⟨434, 288, 8, 8, 64⟩,
  ⟨434, 290, 8, 8, 72⟩,
  ⟨434, 304, 8, 8, 72⟩,
  ⟨434, 306, 8, 8, 64⟩,
  ⟨434, 384, 8, 8, 64⟩,
  ⟨434, 386, 8, 8, 72⟩,
  ⟨434, 400, 8, 8, 72⟩,
  ⟨434, 402, 8, 8, 64⟩,
  ⟨434, 416, 6, 8, 64⟩,
  ⟨434, 418, 4, 8, 58⟩,
  ⟨434, 432, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range433Keys : erdos1011PriceS10A4L5Range433Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range433Domain 433 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range433Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range433Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range433 {R J : Nat}
    (hR : 433 ≤ R ∧ R < 435) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range433Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range433Keys erdos1011PriceS10A4L5Range433Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range433

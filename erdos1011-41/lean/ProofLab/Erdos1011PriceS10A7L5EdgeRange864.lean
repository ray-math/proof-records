import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange864Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange864Table : List Erdos1011PriceWitness := [
  ⟨864, 32, 8, 8, 32⟩,
  ⟨864, 64, 8, 8, 32⟩,
  ⟨864, 96, 8, 10, 52⟩,
  ⟨864, 256, 8, 8, 32⟩,
  ⟨864, 288, 8, 10, 52⟩,
  ⟨864, 320, 8, 10, 52⟩,
  ⟨864, 352, 8, 12, 60⟩,
  ⟨864, 512, 8, 8, 32⟩,
  ⟨864, 544, 8, 10, 52⟩,
  ⟨864, 576, 8, 10, 52⟩,
  ⟨864, 608, 8, 12, 60⟩,
  ⟨864, 768, 8, 10, 52⟩,
  ⟨864, 800, 8, 12, 60⟩,
  ⟨864, 832, 8, 12, 60⟩,
  ⟨864, 864, 0, 14, 56⟩,
  ⟨865, 1, 8, 6, 38⟩,
  ⟨865, 32, 8, 8, 40⟩,
  ⟨865, 33, 8, 8, 64⟩,
  ⟨865, 64, 8, 8, 40⟩,
  ⟨865, 65, 8, 8, 64⟩,
  ⟨865, 96, 6, 10, 68⟩,
  ⟨865, 97, 6, 10, 78⟩,
  ⟨865, 256, 8, 8, 40⟩,
  ⟨865, 257, 8, 8, 64⟩,
  ⟨865, 288, 6, 10, 68⟩,
  ⟨865, 289, 6, 10, 78⟩,
  ⟨865, 320, 6, 10, 68⟩,
  ⟨865, 321, 6, 10, 78⟩,
  ⟨865, 352, 6, 10, 78⟩,
  ⟨865, 353, 6, 12, 78⟩,
  ⟨865, 512, 8, 8, 40⟩,
  ⟨865, 513, 8, 8, 64⟩,
  ⟨865, 544, 6, 10, 68⟩,
  ⟨865, 545, 6, 10, 78⟩,
  ⟨865, 576, 6, 10, 68⟩,
  ⟨865, 577, 6, 10, 78⟩,
  ⟨865, 608, 6, 10, 78⟩,
  ⟨865, 609, 6, 12, 78⟩,
  ⟨865, 768, 6, 10, 68⟩,
  ⟨865, 769, 6, 10, 78⟩,
  ⟨865, 800, 6, 10, 78⟩,
  ⟨865, 801, 6, 12, 78⟩,
  ⟨865, 832, 6, 10, 78⟩,
  ⟨865, 833, 6, 12, 78⟩,
  ⟨865, 864, 4, 12, 74⟩,
  ⟨865, 865, 0, 12, 70⟩,
  ⟨866, 2, 8, 6, 38⟩,
  ⟨866, 32, 8, 8, 40⟩,
  ⟨866, 34, 8, 8, 64⟩,
  ⟨866, 64, 8, 8, 40⟩,
  ⟨866, 66, 8, 8, 64⟩,
  ⟨866, 96, 6, 10, 68⟩,
  ⟨866, 98, 6, 10, 78⟩,
  ⟨866, 256, 8, 8, 40⟩,
  ⟨866, 258, 8, 8, 64⟩,
  ⟨866, 288, 6, 10, 68⟩,
  ⟨866, 290, 6, 10, 78⟩,
  ⟨866, 320, 6, 10, 68⟩,
  ⟨866, 322, 6, 10, 78⟩,
  ⟨866, 352, 6, 10, 78⟩,
  ⟨866, 354, 6, 12, 78⟩,
  ⟨866, 512, 8, 8, 40⟩,
  ⟨866, 514, 8, 8, 64⟩,
  ⟨866, 544, 6, 10, 68⟩,
  ⟨866, 546, 6, 10, 78⟩,
  ⟨866, 576, 6, 10, 68⟩,
  ⟨866, 578, 6, 10, 78⟩,
  ⟨866, 608, 6, 10, 78⟩,
  ⟨866, 610, 6, 12, 78⟩,
  ⟨866, 768, 6, 10, 68⟩,
  ⟨866, 770, 6, 10, 78⟩,
  ⟨866, 800, 6, 10, 78⟩,
  ⟨866, 802, 6, 12, 78⟩,
  ⟨866, 832, 6, 10, 78⟩,
  ⟨866, 834, 6, 12, 78⟩,
  ⟨866, 864, 4, 12, 74⟩,
  ⟨866, 866, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange864Keys : erdos1011PriceS10A7L5EdgeRange864Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange864Domain 864 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange864Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange864Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange864 {R J : Nat}
    (hR : 864 ≤ R ∧ R < 867) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange864Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange864Keys erdos1011PriceS10A7L5EdgeRange864Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange864

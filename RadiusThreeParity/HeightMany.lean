import RadiusThreeParity.HeightManyData
import RadiusThreeParity.Convergence

namespace RadiusThreeParity.HeightMany

set_option maxHeartbeats 0

private theorem check0_1 : check0_1Value = true := by native_decide
private theorem check0_7 : check0_7Value = true := by native_decide
private theorem check0_8 : check0_8Value = true := by native_decide
private theorem check0_9 : check0_9Value = true := by native_decide
private theorem check0_10 : check0_10Value = true := by native_decide
private theorem check1_16 : check1_16Value = true := by native_decide
private theorem check1_17 : check1_17Value = true := by native_decide
private theorem check1_18 : check1_18Value = true := by native_decide
private theorem check1_19 : check1_19Value = true := by native_decide
private theorem check2_25 : check2_25Value = true := by native_decide
private theorem check2_26 : check2_26Value = true := by native_decide
private theorem check2_27 : check2_27Value = true := by native_decide
private theorem check2_28 : check2_28Value = true := by native_decide
private theorem check3_34 : check3_34Value = true := by native_decide
private theorem check3_35 : check3_35Value = true := by native_decide
private theorem check3_36 : check3_36Value = true := by native_decide
private theorem check3_37 : check3_37Value = true := by native_decide
private theorem check4_43 : check4_43Value = true := by native_decide
private theorem check4_44 : check4_44Value = true := by native_decide
private theorem check4_45 : check4_45Value = true := by native_decide
private theorem check4_46 : check4_46Value = true := by native_decide
private theorem check5_52 : check5_52Value = true := by native_decide
private theorem check5_53 : check5_53Value = true := by native_decide
private theorem check5_54 : check5_54Value = true := by native_decide
private theorem check5_55 : check5_55Value = true := by native_decide
private theorem check6_61 : check6_61Value = true := by native_decide
private theorem check6_62 : check6_62Value = true := by native_decide
private theorem check6_63 : check6_63Value = true := by native_decide
private theorem check6_64 : check6_64Value = true := by native_decide
private theorem check7_70 : check7_70Value = true := by native_decide
private theorem check7_71 : check7_71Value = true := by native_decide
private theorem check7_72 : check7_72Value = true := by native_decide
private theorem check7_73 : check7_73Value = true := by native_decide
private theorem check8_79 : check8_79Value = true := by native_decide
private theorem check8_80 : check8_80Value = true := by native_decide
private theorem check8_81 : check8_81Value = true := by native_decide
private theorem check8_82 : check8_82Value = true := by native_decide
private theorem check9_88 : check9_88Value = true := by native_decide
private theorem check9_89 : check9_89Value = true := by native_decide
private theorem check9_90 : check9_90Value = true := by native_decide
private theorem check9_91 : check9_91Value = true := by native_decide
private theorem check10_97 : check10_97Value = true := by native_decide
private theorem check10_98 : check10_98Value = true := by native_decide
private theorem check10_99 : check10_99Value = true := by native_decide
private theorem check10_100 : check10_100Value = true := by native_decide
private theorem check11_106 : check11_106Value = true := by native_decide
private theorem check11_107 : check11_107Value = true := by native_decide
private theorem check11_108 : check11_108Value = true := by native_decide
private theorem check11_109 : check11_109Value = true := by native_decide
private theorem check12_115 : check12_115Value = true := by native_decide
private theorem check12_116 : check12_116Value = true := by native_decide
private theorem check12_117 : check12_117Value = true := by native_decide
private theorem check12_118 : check12_118Value = true := by native_decide
private theorem check13_124 : check13_124Value = true := by native_decide
private theorem check13_125 : check13_125Value = true := by native_decide
private theorem check13_126 : check13_126Value = true := by native_decide
private theorem check13_127 : check13_127Value = true := by native_decide
private theorem check14_133 : check14_133Value = true := by native_decide
private theorem check14_134 : check14_134Value = true := by native_decide
private theorem check14_135 : check14_135Value = true := by native_decide
private theorem check14_136 : check14_136Value = true := by native_decide
private theorem check15_142 : check15_142Value = true := by native_decide
private theorem check15_143 : check15_143Value = true := by native_decide
private theorem check15_144 : check15_144Value = true := by native_decide
private theorem check15_145 : check15_145Value = true := by native_decide
private theorem check16_151 : check16_151Value = true := by native_decide
private theorem check16_152 : check16_152Value = true := by native_decide
private theorem check16_153 : check16_153Value = true := by native_decide
private theorem check16_154 : check16_154Value = true := by native_decide
private theorem check17_160 : check17_160Value = true := by native_decide
private theorem check17_161 : check17_161Value = true := by native_decide
private theorem check17_162 : check17_162Value = true := by native_decide
private theorem check17_163 : check17_163Value = true := by native_decide
private theorem check18_169 : check18_169Value = true := by native_decide
private theorem check18_170 : check18_170Value = true := by native_decide
private theorem check18_171 : check18_171Value = true := by native_decide
private theorem check18_172 : check18_172Value = true := by native_decide
private theorem check19_176 : check19_176Value = true := by native_decide
private theorem check20_179 : check20_179Value = true := by native_decide
private theorem check21_185 : check21_185Value = true := by native_decide
private theorem check21_186 : check21_186Value = true := by native_decide
private theorem check21_187 : check21_187Value = true := by native_decide
private theorem check21_188 : check21_188Value = true := by native_decide
private theorem check22_194 : check22_194Value = true := by native_decide
private theorem check22_195 : check22_195Value = true := by native_decide
private theorem check22_196 : check22_196Value = true := by native_decide
private theorem check22_197 : check22_197Value = true := by native_decide
private theorem check23_203 : check23_203Value = true := by native_decide
private theorem check23_204 : check23_204Value = true := by native_decide
private theorem check23_205 : check23_205Value = true := by native_decide
private theorem check23_206 : check23_206Value = true := by native_decide
private theorem check24_212 : check24_212Value = true := by native_decide
private theorem check24_213 : check24_213Value = true := by native_decide
private theorem check24_214 : check24_214Value = true := by native_decide
private theorem check24_215 : check24_215Value = true := by native_decide
private theorem check25_221 : check25_221Value = true := by native_decide
private theorem check25_222 : check25_222Value = true := by native_decide
private theorem check25_223 : check25_223Value = true := by native_decide
private theorem check25_224 : check25_224Value = true := by native_decide
private theorem check26_230 : check26_230Value = true := by native_decide
private theorem check26_231 : check26_231Value = true := by native_decide
private theorem check26_232 : check26_232Value = true := by native_decide
private theorem check26_233 : check26_233Value = true := by native_decide
private theorem check27_239 : check27_239Value = true := by native_decide
private theorem check27_240 : check27_240Value = true := by native_decide
private theorem check27_241 : check27_241Value = true := by native_decide
private theorem check27_242 : check27_242Value = true := by native_decide
private theorem check28_248 : check28_248Value = true := by native_decide
private theorem check28_249 : check28_249Value = true := by native_decide
private theorem check28_250 : check28_250Value = true := by native_decide
private theorem check28_251 : check28_251Value = true := by native_decide
private theorem check29_257 : check29_257Value = true := by native_decide
private theorem check29_258 : check29_258Value = true := by native_decide
private theorem check29_259 : check29_259Value = true := by native_decide
private theorem check29_260 : check29_260Value = true := by native_decide
private theorem check30_266 : check30_266Value = true := by native_decide
private theorem check30_267 : check30_267Value = true := by native_decide
private theorem check30_268 : check30_268Value = true := by native_decide
private theorem check30_269 : check30_269Value = true := by native_decide
private theorem check31_275 : check31_275Value = true := by native_decide
private theorem check31_276 : check31_276Value = true := by native_decide
private theorem check31_277 : check31_277Value = true := by native_decide
private theorem check31_278 : check31_278Value = true := by native_decide
private theorem check32_284 : check32_284Value = true := by native_decide
private theorem check32_285 : check32_285Value = true := by native_decide
private theorem check32_286 : check32_286Value = true := by native_decide
private theorem check32_287 : check32_287Value = true := by native_decide
private theorem check33_291 : check33_291Value = true := by native_decide
private theorem check33_292 : check33_292Value = true := by native_decide
private theorem check33_293 : check33_293Value = true := by native_decide
private theorem check33_294 : check33_294Value = true := by native_decide
private theorem check34_298 : check34_298Value = true := by native_decide
private theorem check34_299 : check34_299Value = true := by native_decide
private theorem check34_300 : check34_300Value = true := by native_decide
private theorem check34_301 : check34_301Value = true := by native_decide
private theorem check35_305 : check35_305Value = true := by native_decide
private theorem check35_306 : check35_306Value = true := by native_decide
private theorem check35_307 : check35_307Value = true := by native_decide
private theorem check35_308 : check35_308Value = true := by native_decide
private theorem check36_312 : check36_312Value = true := by native_decide
private theorem check36_313 : check36_313Value = true := by native_decide
private theorem check36_314 : check36_314Value = true := by native_decide
private theorem check36_315 : check36_315Value = true := by native_decide
private theorem check37_319 : check37_319Value = true := by native_decide
private theorem check38_322 : check38_322Value = true := by native_decide
private theorem check39_328 : check39_328Value = true := by native_decide
private theorem check39_329 : check39_329Value = true := by native_decide
private theorem check39_330 : check39_330Value = true := by native_decide
private theorem check39_331 : check39_331Value = true := by native_decide
private theorem check40_337 : check40_337Value = true := by native_decide
private theorem check40_338 : check40_338Value = true := by native_decide
private theorem check40_339 : check40_339Value = true := by native_decide
private theorem check40_340 : check40_340Value = true := by native_decide
private theorem check41_346 : check41_346Value = true := by native_decide
private theorem check41_347 : check41_347Value = true := by native_decide
private theorem check41_348 : check41_348Value = true := by native_decide
private theorem check41_349 : check41_349Value = true := by native_decide
private theorem check42_355 : check42_355Value = true := by native_decide
private theorem check42_356 : check42_356Value = true := by native_decide
private theorem check42_357 : check42_357Value = true := by native_decide
private theorem check42_358 : check42_358Value = true := by native_decide
private theorem check43_364 : check43_364Value = true := by native_decide
private theorem check43_365 : check43_365Value = true := by native_decide
private theorem check43_366 : check43_366Value = true := by native_decide
private theorem check43_367 : check43_367Value = true := by native_decide
private theorem check44_373 : check44_373Value = true := by native_decide
private theorem check44_374 : check44_374Value = true := by native_decide
private theorem check44_375 : check44_375Value = true := by native_decide
private theorem check44_376 : check44_376Value = true := by native_decide
private theorem check45_382 : check45_382Value = true := by native_decide
private theorem check45_383 : check45_383Value = true := by native_decide
private theorem check45_384 : check45_384Value = true := by native_decide
private theorem check45_385 : check45_385Value = true := by native_decide
private theorem check46_391 : check46_391Value = true := by native_decide
private theorem check46_392 : check46_392Value = true := by native_decide
private theorem check46_393 : check46_393Value = true := by native_decide
private theorem check46_394 : check46_394Value = true := by native_decide
private theorem check47_398 : check47_398Value = true := by native_decide
private theorem check47_399 : check47_399Value = true := by native_decide
private theorem check47_400 : check47_400Value = true := by native_decide
private theorem check47_401 : check47_401Value = true := by native_decide
private theorem check48_405 : check48_405Value = true := by native_decide
private theorem check48_406 : check48_406Value = true := by native_decide
private theorem check48_407 : check48_407Value = true := by native_decide
private theorem check48_408 : check48_408Value = true := by native_decide
private theorem check49_412 : check49_412Value = true := by native_decide
private theorem check49_413 : check49_413Value = true := by native_decide
private theorem check49_414 : check49_414Value = true := by native_decide
private theorem check49_415 : check49_415Value = true := by native_decide
private theorem check50_419 : check50_419Value = true := by native_decide
private theorem check50_420 : check50_420Value = true := by native_decide
private theorem check50_421 : check50_421Value = true := by native_decide
private theorem check50_422 : check50_422Value = true := by native_decide
private theorem check51_426 : check51_426Value = true := by native_decide
private theorem check51_427 : check51_427Value = true := by native_decide
private theorem check51_428 : check51_428Value = true := by native_decide
private theorem check51_429 : check51_429Value = true := by native_decide
private theorem check52_433 : check52_433Value = true := by native_decide
private theorem check52_434 : check52_434Value = true := by native_decide
private theorem check52_435 : check52_435Value = true := by native_decide
private theorem check52_436 : check52_436Value = true := by native_decide
private theorem check53_440 : check53_440Value = true := by native_decide
private theorem check53_441 : check53_441Value = true := by native_decide
private theorem check53_442 : check53_442Value = true := by native_decide
private theorem check53_443 : check53_443Value = true := by native_decide
private theorem check54_447 : check54_447Value = true := by native_decide
private theorem check54_448 : check54_448Value = true := by native_decide
private theorem check54_449 : check54_449Value = true := by native_decide
private theorem check54_450 : check54_450Value = true := by native_decide
private theorem check0_452 : check0_452Value = true := by native_decide
private theorem check0_453 : check0_453Value = true := by native_decide
private theorem check0_455 : check0_455Value = true := by native_decide
private theorem check0_460 : check0_460Value = true := by native_decide
private theorem check0_461 : check0_461Value = true := by native_decide
private theorem check0_462 : check0_462Value = true := by native_decide
private theorem check0_463 : check0_463Value = true := by native_decide
private theorem check1_465 : check1_465Value = true := by native_decide
private theorem check1_466 : check1_466Value = true := by native_decide
private theorem check1_470 : check1_470Value = true := by native_decide

theorem trace (orb : MovingOrbit n) (maximum : Int) (odd : (n + 1) % 2 = 1)
    (valid : mode.validRange (2 * maximum - orb.center 0))
    (center : ∀ t, orb.center t = orb.center 0) (upper : ∀ t i, orb.height t i ≤ maximum)
    (base : HeightTrace (liftHeightGraph RunData.liveGraph RunData.current mode) orb mode maximum) :
    HeightTrace (restricted.graph mode.classes) orb mode maximum := by
  have h : HeightTrace (graph1.graph mode.classes) orb mode maximum :=
    fun t i => liftCheck_sound mode (by decide) RunData.current graph1 Local.allowed RunData.liveSelector check0_1 _ _ _ (base t i)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph1 graph4 graph5 buckets5 (lookupPairLevel 3 levels6) check0_7 check0_8)
    (projectionMerge_sound mode graph4 graph5 graph3 check0_9 check0_10)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph3 graph13 graph14 buckets14 (lookupPairLevel 3 levels15) check1_16 check1_17)
    (projectionMerge_sound mode graph13 graph14 graph12 check1_18 check1_19)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph12 graph22 graph23 buckets23 (lookupPairLevel 3 levels24) check2_25 check2_26)
    (projectionMerge_sound mode graph22 graph23 graph21 check2_27 check2_28)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph21 graph31 graph32 buckets32 (lookupPairLevel 3 levels33) check3_34 check3_35)
    (projectionMerge_sound mode graph31 graph32 graph30 check3_36 check3_37)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph30 graph40 graph41 buckets41 (lookupPairLevel 3 levels42) check4_43 check4_44)
    (projectionMerge_sound mode graph40 graph41 graph39 check4_45 check4_46)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph39 graph49 graph50 buckets50 (lookupPairLevel 3 levels51) check5_52 check5_53)
    (projectionMerge_sound mode graph49 graph50 graph48 check5_54 check5_55)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph48 graph58 graph59 buckets59 (lookupPairLevel 3 levels60) check6_61 check6_62)
    (projectionMerge_sound mode graph58 graph59 graph57 check6_63 check6_64)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph57 graph67 graph68 buckets68 (lookupPairLevel 3 levels69) check7_70 check7_71)
    (projectionMerge_sound mode graph67 graph68 graph66 check7_72 check7_73)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph66 graph76 graph77 buckets77 (lookupPairLevel 3 levels78) check8_79 check8_80)
    (projectionMerge_sound mode graph76 graph77 graph75 check8_81 check8_82)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph75 graph85 graph86 buckets86 (lookupPairLevel 3 levels87) check9_88 check9_89)
    (projectionMerge_sound mode graph85 graph86 graph84 check9_90 check9_91)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph84 graph94 graph95 buckets95 (lookupPairLevel 3 levels96) check10_97 check10_98)
    (projectionMerge_sound mode graph94 graph95 graph93 check10_99 check10_100)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph93 graph103 graph104 buckets104 (lookupPairLevel 3 levels105) check11_106 check11_107)
    (projectionMerge_sound mode graph103 graph104 graph102 check11_108 check11_109)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph102 graph112 graph113 buckets113 (lookupPairLevel 3 levels114) check12_115 check12_116)
    (projectionMerge_sound mode graph112 graph113 graph111 check12_117 check12_118)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph111 graph121 graph122 buckets122 (lookupPairLevel 3 levels123) check13_124 check13_125)
    (projectionMerge_sound mode graph121 graph122 graph120 check13_126 check13_127)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph120 graph130 graph131 buckets131 (lookupPairLevel 3 levels132) check14_133 check14_134)
    (projectionMerge_sound mode graph130 graph131 graph129 check14_135 check14_136)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph129 graph139 graph140 buckets140 (lookupPairLevel 3 levels141) check15_142 check15_143)
    (projectionMerge_sound mode graph139 graph140 graph138 check15_144 check15_145)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph138 graph148 graph149 buckets149 (lookupPairLevel 3 levels150) check16_151 check16_152)
    (projectionMerge_sound mode graph148 graph149 graph147 check16_153 check16_154)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph147 graph157 graph158 buckets158 (lookupPairLevel 3 levels159) check17_160 check17_161)
    (projectionMerge_sound mode graph157 graph158 graph156 check17_162 check17_163)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph156 graph166 graph167 buckets167 (lookupPairLevel 3 levels168) check18_169 check18_170)
    (projectionMerge_sound mode graph166 graph167 graph165 check18_171 check18_172)
  have h := h.rank odd 5 (by decide) (certifiedHeightWeight 5 3 (0 : Int) (signed data176)) (fun v => sparseInt sparse175 (v.key 3)) (heightRankCheck_sound mode 5 (certifiedHeightWeight 5 3 (0 : Int) (signed data176)) (fun v => sparseInt sparse175 (v.key 3)) graph165 graph174 check19_176)
  have h := h.prune odd valid center upper (heightPruning mode graph174 graph178 (fun v => levels178[v.key 3]?.getD 1) check20_179)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph178 graph182 graph183 buckets183 (lookupPairLevel 3 levels184) check21_185 check21_186)
    (projectionMerge_sound mode graph182 graph183 graph181 check21_187 check21_188)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph181 graph191 graph192 buckets192 (lookupPairLevel 3 levels193) check22_194 check22_195)
    (projectionMerge_sound mode graph191 graph192 graph190 check22_196 check22_197)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph190 graph200 graph201 buckets201 (lookupPairLevel 3 levels202) check23_203 check23_204)
    (projectionMerge_sound mode graph200 graph201 graph199 check23_205 check23_206)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph199 graph209 graph210 buckets210 (lookupPairLevel 3 levels211) check24_212 check24_213)
    (projectionMerge_sound mode graph209 graph210 graph208 check24_214 check24_215)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph208 graph218 graph219 buckets219 (lookupPairLevel 3 levels220) check25_221 check25_222)
    (projectionMerge_sound mode graph218 graph219 graph217 check25_223 check25_224)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph217 graph227 graph228 buckets228 (lookupPairLevel 3 levels229) check26_230 check26_231)
    (projectionMerge_sound mode graph227 graph228 graph226 check26_232 check26_233)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph226 graph236 graph237 buckets237 (lookupPairLevel 3 levels238) check27_239 check27_240)
    (projectionMerge_sound mode graph236 graph237 graph235 check27_241 check27_242)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph235 graph245 graph246 buckets246 (lookupPairLevel 3 levels247) check28_248 check28_249)
    (projectionMerge_sound mode graph245 graph246 graph244 check28_250 check28_251)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph244 graph254 graph255 buckets255 (lookupPairLevel 3 levels256) check29_257 check29_258)
    (projectionMerge_sound mode graph254 graph255 graph253 check29_259 check29_260)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph253 graph263 graph264 buckets264 (lookupPairLevel 3 levels265) check30_266 check30_267)
    (projectionMerge_sound mode graph263 graph264 graph262 check30_268 check30_269)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph262 graph272 graph273 buckets273 (lookupPairLevel 3 levels274) check31_275 check31_276)
    (projectionMerge_sound mode graph272 graph273 graph271 check31_277 check31_278)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph271 graph281 graph282 buckets282 (lookupPairLevel 3 levels283) check32_284 check32_285)
    (projectionMerge_sound mode graph281 graph282 graph280 check32_286 check32_287)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph280 graph289 graph280 buckets289 (lookupPairLevel 3 levels290) check33_291 check33_292)
    (projectionMerge_sound mode graph289 graph280 graph289 check33_293 check33_294)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph289 graph296 graph289 buckets296 (lookupPairLevel 3 levels297) check34_298 check34_299)
    (projectionMerge_sound mode graph296 graph289 graph296 check34_300 check34_301)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph296 graph303 graph296 buckets303 (lookupPairLevel 3 levels304) check35_305 check35_306)
    (projectionMerge_sound mode graph303 graph296 graph303 check35_307 check35_308)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph303 graph310 graph303 buckets310 (lookupPairLevel 3 levels311) check36_312 check36_313)
    (projectionMerge_sound mode graph310 graph303 graph310 check36_314 check36_315)
  have h := h.rank odd 5 (by decide) (certifiedHeightWeight 5 3 (-2 : Int) (signed data319)) (fun v => sparseInt sparse318 (v.key 3)) (heightRankCheck_sound mode 5 (certifiedHeightWeight 5 3 (-2 : Int) (signed data319)) (fun v => sparseInt sparse318 (v.key 3)) graph310 graph317 check37_319)
  have h := h.prune odd valid center upper (heightPruning mode graph317 graph321 (fun v => levels321[v.key 3]?.getD 1) check38_322)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph321 graph325 graph326 buckets326 (lookupPairLevel 3 levels327) check39_328 check39_329)
    (projectionMerge_sound mode graph325 graph326 graph324 check39_330 check39_331)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph324 graph334 graph335 buckets335 (lookupPairLevel 3 levels336) check40_337 check40_338)
    (projectionMerge_sound mode graph334 graph335 graph333 check40_339 check40_340)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph333 graph343 graph344 buckets344 (lookupPairLevel 3 levels345) check41_346 check41_347)
    (projectionMerge_sound mode graph343 graph344 graph342 check41_348 check41_349)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph342 graph352 graph353 buckets353 (lookupPairLevel 3 levels354) check42_355 check42_356)
    (projectionMerge_sound mode graph352 graph353 graph351 check42_357 check42_358)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph351 graph361 graph362 buckets362 (lookupPairLevel 3 levels363) check43_364 check43_365)
    (projectionMerge_sound mode graph361 graph362 graph360 check43_366 check43_367)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph360 graph370 graph371 buckets371 (lookupPairLevel 3 levels372) check44_373 check44_374)
    (projectionMerge_sound mode graph370 graph371 graph369 check44_375 check44_376)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph369 graph379 graph380 buckets380 (lookupPairLevel 3 levels381) check45_382 check45_383)
    (projectionMerge_sound mode graph379 graph380 graph378 check45_384 check45_385)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph378 graph388 graph389 buckets389 (lookupPairLevel 3 levels390) check46_391 check46_392)
    (projectionMerge_sound mode graph388 graph389 graph387 check46_393 check46_394)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph387 graph387 graph396 buckets396 (lookupPairLevel 3 levels397) check47_398 check47_399)
    (projectionMerge_sound mode graph387 graph396 graph396 check47_400 check47_401)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph396 graph396 graph403 buckets403 (lookupPairLevel 3 levels404) check48_405 check48_406)
    (projectionMerge_sound mode graph396 graph403 graph403 check48_407 check48_408)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph403 graph403 graph410 buckets410 (lookupPairLevel 3 levels411) check49_412 check49_413)
    (projectionMerge_sound mode graph403 graph410 graph410 check49_414 check49_415)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph410 graph410 graph417 buckets417 (lookupPairLevel 3 levels418) check50_419 check50_420)
    (projectionMerge_sound mode graph410 graph417 graph417 check50_421 check50_422)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph417 graph417 graph424 buckets424 (lookupPairLevel 3 levels425) check51_426 check51_427)
    (projectionMerge_sound mode graph417 graph424 graph424 check51_428 check51_429)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph424 graph424 graph431 buckets431 (lookupPairLevel 3 levels432) check52_433 check52_434)
    (projectionMerge_sound mode graph424 graph431 graph431 check52_435 check52_436)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph431 graph431 graph438 buckets438 (lookupPairLevel 3 levels439) check53_440 check53_441)
    (projectionMerge_sound mode graph431 graph438 graph438 check53_442 check53_443)
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph438 graph438 graph445 buckets445 (lookupPairLevel 3 levels446) check54_447 check54_448)
    (projectionMerge_sound mode graph438 graph445 graph445 check54_449 check54_450)
  exact h



theorem caseProof : HeightCase mode := by
  intro n orb maximum odd valid center upper base
  have h := trace orb maximum odd valid center upper base
  have noSingleton := noSingleton_of_scan h odd check0_452 check0_453
  have h := h.removeSingletons noSingleton check0_455
  have h := h.closeCatalog odd valid center upper (pairClosure mode graph455 graph457 graph458 buckets458 (lookupPairLevel 3 levels459) check0_460 check0_461)
    (projectionMerge_sound mode graph457 graph458 graph457 check0_462 check0_463)
  exact noDepartures_of_scan h odd upper driftData check1_465 check1_466 check1_470


end RadiusThreeParity.HeightMany
